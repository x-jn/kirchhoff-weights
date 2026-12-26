module

public import Weights.ClusterReconstruction
public import Weights.ClusterScaled

@[expose] public section

/-!
# Reconstructed histories for damped and undamped scalar arcs

The step operator agrees with the physical oscillator at its section
time. The sup norm estimates apply also at intermediate times.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set Real

variable {B r C : ℝ} {σ ω : Param} {N i : ℕ} {D ρ : ℕ → ℝ} {c : ℕ → ℝ → ℝ}

theorem continuous_packed_slice {X : Type*} [TopologicalSpace X]
    {D : X → ℕ → ℝ} {c : X → ℕ → ℝ → ℝ}
    (h : ∀ x, Physical B N (D x) (c x)) (ρ : ℕ → ℝ) (i : ℕ)
    (hD : Continuous (fun x => D x i))
    (hc : ContinuousOn (fun p : X × ℝ => c p.1 i p.2)
      {p | p.2 ∈ Icc 0 (D p.1 i)}) :
    Continuous (fun x => slice ((h x).regular ρ) i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let Y := X × ↥(Set.Icc (0:ℝ) 1)
  have hd : Continuous (fun p : Y => D p.1 i) := hD.comp continuous_fst
  have htime : Continuous (fun p : Y => D p.1 i * p.2.val) :=
    hd.mul (continuous_subtypeVal.comp continuous_snd)
  have hcoef := hc.comp_continuous (continuous_fst.prodMk htime)
    (fun p => scaled_mem ((h p.1).duration i) p.2.property)
  exact continuous_generator.comp ((hd.prodMk (hd.mul hcoef)).const_smul (ρ i))

/-- Identification of the one-step linear transfer for any solution
of the physical oscillator on a scaled arc. -/
theorem step_eq_endpoint (h : Regular (packed ρ D c)) (hD : 0 < D i)
    {Y : ℝ → Pair} (hy : ContinuousOn Y (Icc 0 (D i)))
    (hode : ∀ s ∈ Ico 0 (D i), HasDerivWithinAt Y
      (ω.1 * ρ i * (Y s).2, -(ω.1 * ρ i) * c i s * (Y s).1 - ω.2 * ρ i * (Y s).2) (Ici s) s) :
    step h ω i (Y 0) = Y (D i) := by
  let X : Trace Pair := fun j s => if j = 0 then Y s else Y (D i)
  have hx : Solves 1 (fun _ => packed ρ D c i) ω (Y 0) (fun j t => X j (D i * t)) := by
    refine solves_packed (n := 1) (ρ := fun _ => ρ i) (D := fun _ => D i)
      (c := fun _ => c i) (Y := X) (fun _ _ => hD) rfl ?_ ?_ ?_
    · intro j hj
      have hj0 : j = 0 := by omega
      subst j
      rfl
    · intro j hj
      have hj0 : j = 0 := by omega
      subst j
      exact hy
    · intro j hj
      have hj0 : j = 0 := by omega
      subst j
      exact hode
  have hk : Regular (fun _ => packed ρ D c i) := fun _ => h i
  have heq := (hx.unique (history_solves hk ω (Y 0) 1) hk).2
  rw [history_zero] at heq
  exact heq.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Kernel E}
  {z : E} {Y Z : Trace E} {a : ℕ → ℝ}

theorem Solves.hsmall (hy : Solves N K ω z Y) (hz : Solves N K σ z Z)
    (ha : Controls N K a) (hA : cost N a ≤ 1) (hC : 1 ≤ C) (hr : 14*C ≤ r)
    (hσ : ‖σ‖ + 2 ≤ C * r) (h0 : ‖z‖ ≤ C) (hω : ω ∈ interval σ r) :
    Within N (Y-Z) (tolerance r) := by
  have hω' := norm_le_of_mem_interval hω hσ
  have hσ' : ‖σ‖ ≤ C * r := by linarith
  have hc := (norm_nonneg _).trans h0
  have htr := mul_nonneg ((norm_nonneg σ).trans hσ') ha.cost_nonneg
  refine (hy.frequency hz ha hω' hσ' (mem_interval_iff.mp hω) h0).mono ?_
  refine le_trans ?_ (absorb_growth hC hr hA)
  have h1 : radius r * cost N a * C ≤ radius r * C^2 := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hA.trans hC) (radius_pos _).le) hc
  apply mul_le_mul h1 _ (sq_nonneg _) (mul_nonneg (radius_pos _).le (sq_nonneg C))
  rw [sq, ← exp_add, exp_le_exp]
  linarith

variable [CompleteSpace E]

/-- Identification of the reconstructed histories with those of any
arcs realizing the same local rule. -/
theorem responses_eq_deviations {ι : Type*} {σ : ι → Param} {r : ι → ℝ} (z : ι → E)
    (U : ℕ → Responses σ r E → UnitArc E) (hK : Regular K)
    (hU : ∀ j < N, slice hK j = U j (fun l => deviations hK (σ l) (r l) (z l) j)) :
    ∀ n ≤ N, responses σ r z (reconstruct z U) n =
      fun l => deviations hK (σ l) (r l) (z l) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    funext l
    apply deviations_congr
    intro j hj t ht
    have hja : reconstruct z U j = slice hK j := by
      rw [reconstruct_eq, ih j hj (hj.le.trans hn), hU j (hj.trans_le hn)]
    rw [unpack, dite_eq_left (Ico_subset_Icc_self ht), hja]
    rfl

end Kirchhoff.Weights.Cluster
