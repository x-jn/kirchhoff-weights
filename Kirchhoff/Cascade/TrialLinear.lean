module

public import Kirchhoff.Cascade.NetworkInverse
public import Kirchhoff.Cascade.TrialForcing
public import Kirchhoff.Cascade.FarMatching

@[expose] public section

set_option linter.concreteInstances false

/-!
# Continuous active correction for the trial equations

The actual stopped transfers determine the two endpoint rows of every
switch. The two copies of a shared middle are compared in the common
physical internal coordinate. The reference decay controls both data,
leaving the nonlinear step residual to be measured at the receiving node.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.Active

open Gluing Filter UniformInverse

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)]
  {N J : ℕ} {w : ℕ → ℕ} {kind : Wiring.Edge N → K}
  {α κ η μ M ρ : ℝ} {I : ∀ k, S k} {L R : Wiring.Frames S}
  {D : Data N w Pair} {A : Derivatives S}

theorem waits_long [Kirchhoff.Cascade.Growth] {n : ℕ} (hn : n ≤ J)
    (hw : ∀ m, H J (m / 4) ≤ (w m:ℝ)) (m : ℕ) : n ≤ w m := by
  apply Nat.cast_le (α := ℝ) |>.mp
  calc
    (n:ℝ) ≤ J := by exact_mod_cast hn
    _ ≤ H J 0 := by
      refine le_trans ?_ (Gaussian.H_sq_le J 0)
      simpa [pow_two] using (show (J:ℝ) ≤ J * J by exact_mod_cast Nat.le_mul_self J)
    _ ≤ H J (m / 4) := Gaussian.H_mono _ (Nat.zero_le _)
    _ ≤ (w m:ℝ) := hw m

theorem jump_small [Kirchhoff.Cascade.Growth] (hκ : 0 ≤ κ) (hα : 0 ≤ D.α) (hμ : D.α ≤ μ) (hM : 0 ≤ M)
    (hJ : 2 * κ ≤ (μ - D.α) * J) (ht : 2 * M * δ κ J 0 ≤ ρ)
    (hδ : D.δ = δ κ J) (hw : ∀ m, H J (m / 4) ≤ (w m:ℝ))
    (href : Residual.ReferenceDecay D μ M) :
    Wiring.JumpBound κ J (gap D) ρ := by
  intro e f hef
  have hJ' : 2 * κ ≤ μ * J :=
    hJ.trans (mul_le_mul_of_nonneg_right (sub_le_self _ hα) (Nat.cast_nonneg _))
  have hg := gap_bound hκ (hα.trans hμ) hM hJ' hδ hw href e f hef
  rw [mul_comm (min _ _)]
  exact (div_le_iff₀ (lt_min (Wiring.unit_pos ..) (Wiring.unit_pos ..))).mp (hg.trans ht)


theorem targets_small [Kirchhoff.Cascade.Growth] (hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val)
    (b : ℕ) {T : ℕ → Mode N → Transfer} {v : Node N w → Mode N → Directions.Plane}
    (hκ : 0 ≤ κ) (hμ : D.α ≤ μ) (hM : 0 ≤ M)
    (hJ : 2 * κ ≤ (μ - D.α) * J) (ht : 2 * M * δ κ J 0 ≤ ρ)
    (hδ : D.δ = δ κ J) (hw : ∀ m, H J (m / 4) ≤ (w m:ℝ))
    (href : Residual.ReferenceDecay D μ M)
    (hd : ∀ k i, (T k i).toContinuousLinearMap.det = 1)
    (hv : ∀ s i, ‖v s i‖ = 1) :
    Wiring.EndBound I w D.α κ J (targets I hc b T v D) ρ := by
  have ht' : M * δ κ J 0 ≤ ρ :=
    (mul_le_mul_of_nonneg_right (show M ≤ 2*M by linarith) (Gaussian.delta_pos ..).le).trans ht
  intro e j hj
  have h (s : Node N w) (hs : Endpoint s) (j : S (kind s.1)) (hj : j ≠ I (kind s.1)) :
      |datum I hc b T v D s j| ≤ Wiring.width I D.α κ J kind s.1 (Wiring.time s).val j * ρ := by
    rw [← Real.norm_eq_abs, mul_comm (Wiring.width ..)]
    apply (div_le_iff₀ (Wiring.width_pos ..)).mp
    exact (datum_bound (b := b) hc hκ hμ hM hJ hδ hw href hd hv s hs j hj).trans ht'
  have hr := h (right w e) (right_endpoint w e) j hj
  have hl := h (left w e) (left_endpoint w e) j hj
  simp only [right,left,Wiring.time_node] at hr hl
  exact ⟨hr,hl⟩

/-- With one common choice of the cutoff and forcing tolerance, every
trial input admits a continuous choice of physical corrections. -/
theorem linear_solve [Kirchhoff.Cascade.Growth] [Finite K]
    (hA : ∀ k, TrivialKernel (A k))
    (hL : ∀ k, Profile.AtMark (A k) (Wiring.block (L k)) atBot μ)
    (hR : ∀ k, Profile.AtMark (A k) (Wiring.block (R k)) atTop μ)
    (hα : 0 ≤ α) (hμ : α < μ) (hκ : 0 ≤ κ) (hη : 0 < η) (I : ∀ k, S k) :
    ∃ n : ℕ, ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (N J : ℕ) (w : ℕ → ℕ) (kind : Wiring.Edge N → K)
      (hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val)
      (D : Data N w Pair) (F : Maps S) (β E : ℝ) (ω : Mode N → ℝ)
      (σ : ℕ → ℝ) (τ : Stops N w) (v : Node N w → Mode N → Directions.Plane)
      (b : ℕ) (M : ℝ),
    n ≤ J → (∀ m, H J (m / 4) ≤ (w m:ℝ)) → Wiring.Shared I L R kind →
    D.α = α → D.δ = δ κ J → 0 ≤ M → 2 * κ ≤ (μ - α) * J → 2 * M * δ κ J 0 ≤ ρ →
    Residual.ReferenceDecay D μ M →
    (∀ s t, Step s t → ContinuousOn (fun x => τ x s) D.box) → (∀ s i, ‖v s i‖ = 1) →
    (∀ x : D.box, Wiring.ProjectionGap I L R
      (rows I hc b (trialTransfer β E ω σ τ x.val) v) η) →
    (∀ x : D.box, Wiring.ResidualBound I D.α κ J (forcing I hc D F β E ω σ τ x.val) ρ) →
    ∃ u : D.box → Wiring.Table w kind S, Continuous u ∧ ∀ x : D.box,
      Wiring.Recurrence A (forcing I hc D F β E ω σ τ x.val) (u x) ∧
      Joined I D (u x) ∧
      Projected I hc b (trialTransfer β E ω σ τ x.val) v D (u x) ∧
      Small I D κ J (u x) := by
  obtain ⟨n,ρ,hρ,hs⟩ := Wiring.solve.{_,_,0} hA hL hR hα hμ hκ hη I
  refine ⟨n,ρ,hρ,?_⟩
  intro N J w kind hc D F β E ω σ τ v b M hn hw hshare ha hδ hM hJ ht href hτ hv hp hr
  subst α
  let T := fun x : D.box => trialTransfer β E ω σ τ x.val
  have hT (k : ℕ) (i : Mode N) : Continuous fun x => (T x k i).toContinuousLinearMap :=
    (trialTransfer_continuousOn β E ω σ hτ k i).domRestrict
  have hd (x : D.box) (k : ℕ) (i : Mode N) : (T x k i).toContinuousLinearMap.det = 1 :=
    trialTransfer_det β E ω σ τ x.val k i
  obtain ⟨u,hu,hu'⟩ := hs N J w kind (waits_long hn hw) hshare D.box
    (fun x => rows I hc b (T x) v)
    (fun x => targets I hc b (T x) v D)
    (gap D) (fun x => forcing I hc D F β E ω σ τ x.val)
    (rows_continuous I hc b (A := T) hT hd hv)
    (targets_continuous I hc b D (A := T) hT hd hv)
    (forcing_continuous I hc D F β E ω σ hτ) hp
    (fun x => targets_small hc b hκ hμ.le hM hJ ht hδ hw href (hd x) hv)
    (jump_small hκ hα hμ.le hM hJ ht hδ hw href) hr
  exact ⟨u,hu,fun x => ⟨(hu' x).recurrence,(hu' x).joins,(hu' x).lines,(hu' x).small⟩⟩

end Kirchhoff.Cascade.Trial.Active
