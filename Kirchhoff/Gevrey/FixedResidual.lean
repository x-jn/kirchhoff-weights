module

public import Kirchhoff.Cascade.TrialTaylor
public import Kirchhoff.Gevrey.ShortFixedStop
public import Kirchhoff.Gevrey.ScaleTol

@[expose] public section

/-!
# Active residual at fixed energy and baseline

The trial tube has the same amplitude ε in all generations. At κ = 0 the
linear inverse uses just the profile weight. Thus the receiving row carries
the absolute tolerance ρ ε, including its exterior exponential weight.
Forcing is defined on actual fixed-energy arcs, also away from fixed points.

Adapted from Jianuo Xu, `Cascade/TrialForcing` and `Cascade/TrialTaylor`,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section
namespace Kirchhoff.Gevrey.FixedResidual

open Cascade Cascade.Trial Cascade.ActiveSlots Cascade.Gluing Cascade.Trial.ArcTable Filter
open Cascade.Trial.Active (Maps Derivatives Stops Along reference input modeAt corrected
  step_node preceding preceding_step input_continuous corrected_extract modeAt_active
  modeAt_internal_iff Comparison TailDecay ordinary_estimate exterior_estimate loss
  input_external_error)

variable {N : ℕ} {w : ℕ → ℕ} {K : Type*}
  {kind : Wiring.Edge N → K} {S : K → Type*} [∀ k, Fintype (S k)]
  (I : ∀ k, S k) (hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val)
  (D : Data N w Pair) (F : Maps S) (A : Derivatives S)
  (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ) (τ : Stops N w)

def output (x : Table N w Pair) (s t : Node N w) : Chart (S (kind t.1)) :=
  extract (modeAt I hc t) (slot (fixedArc β E ω σ x s (τ x s)))

def forcing (x : Table N w Pair) : Wiring.Table w kind S :=
  fun e j =>
    if h : j.val ≠ -(w e.val:ℤ) then
      let i := preceding j h
      let s := Wiring.node w e i
      Residual.residual (F (kind e) i.val) (reference I hc D s) (input I hc x s)
        (output I hc β E ω σ τ x s (Wiring.node w e j))
    else 0

theorem forcing_step (x : Table N w Pair) {e : Wiring.Edge N}
    {i j : Wiring.Times w e} (h : j.val = i.val + 1) :
    forcing I hc D F β E ω σ τ x e j =
      Residual.residual (F (kind e) i.val) (reference I hc D (Wiring.node w e i))
        (input I hc x (Wiring.node w e i))
        (output I hc β E ω σ τ x (Wiring.node w e i) (Wiring.node w e j)) := by
  have hi : -(w e.val:ℤ) ≤ i.val := i.property.1
  have hj : j.val ≠ -(w e.val:ℤ) := by omega
  have hp : preceding j hj = i := Subtype.ext (show j.val - 1 = i.val by omega)
  subst i
  rw [forcing, dite_eq_left hj]

variable {τ}

theorem output_continuous (ht : ∀ s t, Step s t → ContinuousOn (fun x => τ x s) D.box)
    {s t : Node N w} (h : Step s t) :
    Continuous (fun x : D.box => output I hc β E ω σ τ x.val s t) := by
  have hz : Continuous (fun x : D.box => fixedArc β E ω σ x.val s (τ x.val s)) :=
    (ShortFixed.fixedArc_stop_continuousOn β E ω σ s (ht s t h)).domRestrict
  have hslot : Continuous (slot (ι := Mode N)) := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_fst).prodMk
      ((continuous_apply i).comp continuous_snd)
  exact (extract (modeAt I hc t)).continuous.comp (hslot.comp hz)

theorem forcing_continuous (ht : ∀ s t, Step s t → ContinuousOn (fun x => τ x s) D.box) :
    Continuous (fun x : D.box => forcing I hc D F β E ω σ τ x.val) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro j
  by_cases hj : j.val ≠ -(w e.val:ℤ)
  · let i := preceding j hj
    have hij : j.val = i.val + 1 := preceding_step j hj
    have hu := (input_continuous I hc (Wiring.node w e i)).comp
      (continuous_subtypeVal (p := fun y => y ∈ D.box))
    have hy := output_continuous I hc D β E ω σ ht (step_node hij)
    simp_rw [forcing_step I hc D F β E ω σ τ _ hij, Residual.residual]
    exact (hy.sub continuous_const).sub
      ((fderiv ℝ (F (kind e) i.val) (reference I hc D (Wiring.node w e i))).continuous.comp
        (hu.sub continuous_const))
  · simp only [forcing, dite_eq_right hj]
    exact continuous_const

variable {I hc D F A β E ω σ} {x : Table N w Pair} {u : Wiring.Table w kind S}

theorem correction (ha : Along I hc D F A)
    (hr : Wiring.Recurrence A (forcing I hc D F β E ω σ τ x) u)
    {s t : Node N w} (h : Step s t) :
    ∃ C : Correction (Mode N),
      (∀ i, i ∈ C.active ↔ i.val ∈ activeAt (edge s)) ∧
      C.LinearStep (markMode s) (markMode t) (x s) (fixedArc β E ω σ x s (τ x s)) ∧
      C.Fixed (markMode s) (markMode t) (corrected I hc D u s) (corrected I hc D u t) := by
  obtain ⟨e,i,j,rfl,rfl,hij⟩ := Wiring.step_cases h
  obtain ⟨hF, hval, hder⟩ := ha e i j hij
  have hlin := hr e i j hij
  rw [forcing_step I hc D F β E ω σ τ x hij, hder] at hlin
  have hs := corrected_extract I hc D u (Wiring.node w e i)
  have ht := corrected_extract I hc D u (Wiring.node w e j)
  rw [Wiring.sample_node] at hs ht
  rw [← hval] at ht
  exact h.correction_of_profile (I (kind e)) (hc e) (hc e) hF hlin hs ht

/-- The exact receiving phase pair for each retained active slot, without
any hypothesis on the passive update, at active fixed points. -/
theorem active_exact (ha : Along I hc D F A)
    (hr : Wiring.Recurrence A (forcing I hc D F β E ω σ τ x) u)
    (hfix : ∀ s : Node N w, ∀ i : Mode N, i.val ∈ activeAt (edge s) →
      x s i = corrected I hc D u s i)
    {s t : Node N w} (h : Step s t) (i : Mode N) (hi : i.val ∈ activeAt (edge s))
    (hne : i ≠ markMode t) :
    slot (fixedArc β E ω σ x s (τ x s)) i = x t i := by
  obtain ⟨C, hC, hstep, hfixed⟩ := correction ha hr h
  apply Correction.fixed_slot hstep _ ((hC i).mpr hi) hne
  have he (s₀ : Node N w) (hs : edge s₀ = edge s) :
      Gluing.restrict C.active (markMode s₀) (x s₀) =
        Gluing.restrict C.active (markMode s₀) (corrected I hc D u s₀) := by
    funext j
    unfold Gluing.restrict
    split
    · rename_i hj
      exact hfix s₀ j (hs.symm ▸ (hC j).mp hj.1)
    · rfl
  unfold Correction.Fixed
  rw [he s rfl, he t h.1.symm]
  exact hfixed

/-- At a full fixed point, crossing and conservation of energy recover
the omitted pair, so the full outgoing state equals the next input. -/
theorem exact_step (ha : Along I hc D F A)
    (hr : Wiring.Recurrence A (forcing I hc D F β E ω σ τ x) u)
    {c : Table N w Pair → Table N w Pair}
    (hcorr : c x = corrected I hc D u)
    (hm : Matches c (fixedTransfer β E ω σ τ) x)
    {s t : Node N w} (h : Step s t)
    (h₀ : 0 < margin β E 0 0 (markMode s) (x s))
    (hcross : (fixedArc β E ω σ x s (τ x s)).1 (markMode t) = 0 ∧
      0 < (fixedArc β E ω σ x s (τ x s)).2 (markMode t)) :
    0 < margin β E 0 0 (markMode t) (x t) ∧
    fixedArc β E ω σ x s (τ x s) = fixedInput β E x t := by
  obtain ⟨C, hC, hstep, hfixed⟩ := correction ha hr h
  rw [← hcorr] at hfixed
  have hmatch := matched_of_fixedTransfer hm h hC hcross hstep hfixed
  rw [fixedArc, fixedInput, fixedInput]
  have hs := Gluing.step (ρ := rates ω σ s) (T := τ x s)
    (r' := markMode t) (y' := x t) (C := C) h₀ (by rw [sub_zero]; exact hmatch)
  rwa [sub_zero] at hs

variable {μ α C L M ε ρ : ℝ}

theorem boundedCorrection (ha : Along I hc D F A)
    (hA : ∀ k i, ‖A k i‖ ≤ C)
    (hr : Wiring.Recurrence A (forcing I hc D F β E ω σ τ x) u)
    {s t : Node N w} (h : Step s t) :
    TrialArc.BoundedCorrection C s t x (corrected I hc D u) (fixedArc β E ω σ x s (τ x s)) := by
  obtain ⟨e,i,j,rfl,rfl,hij⟩ := Wiring.step_cases h
  obtain ⟨hF, hval, hder⟩ := ha e i j hij
  have hlin := hr e i j hij
  rw [forcing_step I hc D F β E ω σ τ x hij, hder] at hlin
  have hs := corrected_extract I hc D u (Wiring.node w e i)
  have ht := corrected_extract I hc D u (Wiring.node w e j)
  rw [Wiring.sample_node] at hs ht
  rw [← hval] at ht
  exact TrialArc.BoundedCorrection.of_profile h (I (kind e)) (hc e) (hc e) hF
    (by rw [← hder]; exact hA _ _) hlin hs ht

variable (I hc D F β E ω σ τ)

/-- The same constants work on both tails and on every central passage. -/
def Comparisons (C M : ℝ) (x : Table N w Pair) : Prop :=
  ∀ e : Wiring.Edge N, ∀ i j : Wiring.Times w e, j.val = i.val + 1 →
    let s := Wiring.node w e i
    let t := Wiring.node w e j
    Comparison C M (D.δ (gen s)) (I (kind e)) (chart s = chart t)
      (F (kind e) i.val) (reference I hc D s) (input I hc x s)
      (output I hc β E ω σ τ x s t)

variable {I hc D F β E ω σ τ}

theorem input_error (I : ∀ k, S k)
    (hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val)
    (hx : x ∈ D.box) (hα : 0 ≤ D.α) (hδ : D.δ = fun _ => ε) (hε : 0 ≤ ε) (s : Node N w) :
    ‖input I hc x s - reference I hc D s‖ ≤ D.δ (gen s) := by
  have hp : ∀ j, 0 ≤ D.δ j := by
    rw [hδ]
    exact fun _ => hε
  apply (pi_norm_le_iff_of_nonneg (hp _)).mpr
  intro j
  exact Residual.active_box_bound hx hα hp (modeAt_active I hc s j)
    (profileSlot_ne_omitted _ _ _)

/-- Multiplication by ε is external to the κ = 0 inverse. -/
theorem width_scale (I : ∀ k, S k)
    (hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val)
    (hδ : D.δ = fun _ => ε) (e : Wiring.Edge N) (i : Wiring.Times w e) (j : S (kind e)) :
    Wiring.width I D.α 0 0 kind e i.val j * (ρ * ε) =
      D.scale (Wiring.node w e i) (modeAt I hc (Wiring.node w e i) j) * ρ := by
  have he : Wiring.width I D.α 0 0 kind e i.val j =
      UniformInverse.Profile.weight D.α (Wiring.external I (kind e))
        (Wiring.time (Wiring.node w e i)).val j := by
    simp [Wiring.width, Wiring.unitScale, δ]
  rw [he, Data.scale, hδ, UniformInverse.Profile.weight, Wiring.depth_time]
  by_cases hj : j = I (kind e)
  · rw [ite_eq_left ((modeAt_internal_iff I hc (Wiring.node w e i) j).mpr hj)]
    subst j
    simp [UniformInverse.Profile.exponent, mul_comm]
  · rw [ite_eq_right (mt (modeAt_internal_iff I hc (Wiring.node w e i) j).mp hj),
      UniformInverse.Profile.exponent, Wiring.external_other _ hj, ite_eq_left rfl]
    ring

/-- A preassigned tolerance for every receiving row, for a single trial. -/
theorem Comparisons.residualBound (h : Comparisons I hc D F β E ω σ τ C M x)
    (hx : x ∈ D.box) (hε : 0 ≤ ε) (huε : ε ≤ 1) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hα : 0 ≤ D.α) (hμ : D.α ≤ μ) (hδ : D.δ = fun _ => ε)
    (ht : TailDecay I hc D μ L)
    (ho : (C+M)*ε ≤ ρ) (he : loss C M L D.α * ε ≤ ρ) :
    Wiring.ResidualBound I D.α 0 0 (forcing I hc D F β E ω σ τ x) (ρ * ε) := by
  intro e b hb j
  let a := preceding b hb
  let s := Wiring.node w e a
  let t := Wiring.node w e b
  have hab : b.val = a.val+1 := preceding_step b hb
  have hst : Step s t := step_node hab
  have hu : D.δ (gen s) ≤ 1 := by rw [hδ]; exact huε
  have hq := input_error I hc hx hα hδ hε s
  have h₁ := h e a b hab
  have h₂ := ordinary_estimate h₁ hq (ε := ρ) (by rw [hδ]; exact ho) j
  rw [forcing_step I hc D F β E ω σ τ x hab, width_scale I hc hδ, Data.scale]
  by_cases hj : j = I (kind e)
  · rw [ite_eq_left ((modeAt_internal_iff I hc t j).mpr hj)]
    exact h₂
  rw [ite_eq_right (mt (modeAt_internal_iff I hc t j).mp hj)]
  by_cases hs : chart s = chart t
  · exact exterior_estimate h₁ hs hM hL hα hμ hu hq (Nat.cast_nonneg (depth s))
      (Residual.receiving_depth hst) (by rw [hδ]; exact he) hj (input_external_error hc hx s j hj) (ht s j hj)
  · have hd := ((Residual.step_depth hst).2 hs).2
    rw [hd, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    exact h₂

/-- The threshold is chosen before the number of edges, waiting times,
trial input or actual duration of any local arc. -/
theorem eventually_residualBound (I : ∀ k, S k) (F : Maps S)
    (hα : 0 ≤ α) (hμ : α ≤ μ)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hρ : 0 < ρ) :
    ∀ᶠ J : ℕ in atTop, ∀ {N : ℕ} {w : ℕ → ℕ}
      {kind : Wiring.Edge N → K} {hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val}
      {D : Data N w Pair} {β E : ℝ} {ω : Mode N → ℝ} {σ : ℕ → ℝ} {τ : Stops N w}
      {x : Table N w Pair}, D.α = α → D.δ = (fun _ => Scale.eps J) → TailDecay I hc D μ L →
      x ∈ D.box → Comparisons I hc D F β E ω σ τ C M x →
      Wiring.ResidualBound I D.α 0 0 (forcing I hc D F β E ω σ τ x) (ρ * Scale.eps J) := by
  filter_upwards [Scale.eventually_eps (C+M) hρ,
    Scale.eventually_eps (loss C M L α) hρ] with J h₁ h₂
  intro N w kind hc D β E ω σ τ x ha hd ht hx h
  subst α
  exact h.residualBound hx (Scale.eps_pos J).le (Scale.eps_le_one J) hM hL hα hμ hd ht h₁ h₂

#print axioms forcing_continuous
#print axioms active_exact
#print axioms exact_step
#print axioms Comparisons.residualBound
#print axioms eventually_residualBound

end Kirchhoff.Gevrey.FixedResidual
