module

public import Kirchhoff.Cascade.TrialForcing
public import Kirchhoff.Cascade.ChartResidual
public import Kirchhoff.Cascade.TrialJump
public import Kirchhoff.Cascade.PhysicalRows

@[expose] public section

/-!
# Uniform smallness of the forcing vector

The homogeneous expression for an exterior return is used only on
half-stays. A central flight is estimated in the ordinary norm since the
receiving weight equals one. The proof controls each row before applying
the finite inverse and is independent of the number of edges.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.Active

open ActiveSlots Gluing Filter
open scoped Topology

section OneStep

variable {ι : Type*} [Fintype ι]

/-- Quantitative hypotheses at one exterior slot of a return. -/
structure Exterior (C M ε : ℝ) (f : Chart ι → Chart ι) (p q Y : Chart ι) (j : ι)
    (T : Chart ι → Pair →L[ℝ] Pair) (A : Pair →L[ℝ] Pair) : Prop where
  smooth : ∀ z ∈ segment ℝ p q, ContDiffAt ℝ 2 T z
  first : ∀ z ∈ segment ℝ p q, ‖fderiv ℝ T z‖ ≤ C
  second : ∀ z ∈ segment ℝ p q, Residual.secondNorm T z ≤ C
  homogeneous : ∀ᶠ z in 𝓝 p, f z j = T z (z j)
  returned : Y j = A (q j)
  close : ‖A - T q‖ ≤ M * ε ^ 2


/-- The stopped output is compared with the ideal passage from the
same trial input. The transfer comparison is needed only on stays. -/
structure Comparison (C M ε : ℝ) (I : ι) (stay : Prop) (f : Chart ι → Chart ι)
    (p q Y : Chart ι) : Prop where
  smooth : ∀ z ∈ segment ℝ p q, ContDiffAt ℝ 2 f z
  second : ∀ z ∈ segment ℝ p q, Residual.secondNorm f z ≤ C
  close : ‖Y - f q‖ ≤ M * ε ^ 2
  exterior : stay → ∀ j : ι, j ≠ I → ∃ T A, Exterior C M ε f p q Y j T A

end OneStep

variable {N J : ℕ} {w : ℕ → ℕ} {κ μ α C L M ε : ℝ} {K : Type*}
  {kind : Wiring.Edge N → K} {S : K → Type*} [∀ k, Fintype (S k)]
  {I : ∀ k, S k} {hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val}
  {D : Data N w Pair} {F : Maps S} {A : Derivatives S}
  {β E : ℝ} {ω : Mode N → ℝ} {σ : ℕ → ℝ} {τ : Stops N w}
  {x : Table N w Pair} {u : Wiring.Table w kind S}


theorem Along.boundedCorrection (ha : Along I hc D F A)
    (hA : ∀ k i, ‖A k i‖ ≤ C)
    (hr : Wiring.Recurrence A (forcing I hc D F β E ω σ τ x) u)
    {s t : Node N w} (h : Step s t) :
    TrialArc.BoundedCorrection C s t x (corrected I hc D u) (localArc β E ω σ x s (τ x s)) := by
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

/-- Decay along the whole retained part of a reference orbit. -/
def TailDecay (μ L : ℝ) : Prop :=
  ∀ s : Node N w, ∀ j : S (kind s.1), j ≠ I (kind s.1) →
    ‖reference I hc D s j‖ ≤ L * Real.exp (-μ * depth s)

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
    (hx : x ∈ D.box) (hα : 0 ≤ D.α) (hδ : D.δ = δ κ J) (s : Node N w) :
    ‖input I hc x s - reference I hc D s‖ ≤ D.δ (gen s) := by
  have hp : ∀ j, 0 ≤ D.δ j := by
    rw [hδ]
    exact fun j => (Gaussian.delta_pos _ _ _).le
  apply (pi_norm_le_iff_of_nonneg (hp _)).mpr
  intro j
  exact Residual.active_box_bound hx hα hp (modeAt_active I hc s j)
    (profileSlot_ne_omitted _ _ _)

theorem input_external_error (hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val)
    (hx : x ∈ D.box) (s : Node N w) (j : S (kind s.1)) (hj : j ≠ I (kind s.1)) :
    ‖input I hc x s j - reference I hc D s j‖ ≤
      D.δ (gen s) * Real.exp (-D.α * depth s) := by
  have h := D.active hx s (modeAt I hc s j) (modeAt_active I hc s j)
    (profileSlot_ne_omitted _ _ _)
  rw [Data.scale, ite_eq_right (mt (modeAt_internal_iff I hc s j).mp hj)] at h
  exact h


theorem ordinary_estimate {ι : Type*} [Fintype ι]
    {F : Chart ι → Chart ι} {p q Y : Chart ι} {I : ι} {stay : Prop} {r : ℝ}
    (h : Comparison C M r I stay F p q Y) (hq : ‖q-p‖ ≤ r)
    (hsmall : (C+M)*r ≤ ε) (j : ι) :
    ‖Residual.residual F p q Y j‖ ≤ r * ε := by
  have hr := (norm_nonneg _).trans hq
  refine (Residual.chart_bound h.smooth h.second hq h.close j).trans ?_
  rw [pow_two, ← mul_assoc, mul_comm r ε]
  exact mul_le_mul_of_nonneg_right hsmall hr

def loss (C M L α : ℝ) : ℝ := (C + C * L + M * (L + 1)) * Real.exp α

theorem exterior_estimate {ι : Type*} [Fintype ι]
    {F : Chart ι → Chart ι} {p q Y : Chart ι} {I : ι} {stay : Prop} {r d d' : ℝ}
    (h : Comparison C M r I stay F p q Y) (hs : stay)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hα : 0 ≤ α) (hμ : α ≤ μ) (hr : r ≤ 1)
    (hq : ‖q-p‖ ≤ r) (hd : 0 ≤ d) (hd' : d' ≤ d + 1)
    (hsmall : loss C M L α * r ≤ ε)
    {j : ι} (hj : j ≠ I) (hz : ‖q j - p j‖ ≤ r * Real.exp (-α*d))
    (hp : ‖p j‖ ≤ L * Real.exp (-μ*d)) :
    ‖Residual.residual F p q Y j‖ ≤ r * Real.exp (-α*d') * ε := by
  obtain ⟨T, A, hT⟩ := h.exterior hs j hj
  have h₀ := (norm_nonneg _).trans hq
  refine (Residual.external_bound h.smooth hT.smooth hT.first hT.second hM hL hα hμ hr hq
    hT.homogeneous hT.returned hT.close hd hd' hz hp).trans ?_
  rw [pow_two, ← mul_assoc, mul_comm (_ * Real.exp _) ε, ← mul_assoc ε]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall h₀) (Real.exp_pos _).le


theorem width_eq (I : ∀ k, S k)
    (hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val)
    (hδ : D.δ = δ κ J) (e : Wiring.Edge N) (i : Wiring.Times w e) (j : S (kind e)) :
    Wiring.width I D.α κ J kind e i.val j =
      D.scale (Wiring.node w e i) (modeAt I hc (Wiring.node w e i) j) := by
  rw [scale_eq I hc D hδ (Wiring.node w e i) j, Wiring.time_node e i]
  rfl


/-- A preassigned tolerance for every receiving row, for a single trial. -/
theorem Comparisons.residualBound (h : Comparisons I hc D F β E ω σ τ C M x)
    (hx : x ∈ D.box) (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hα : 0 ≤ D.α) (hμ : D.α ≤ μ) (hδ : D.δ = δ κ J)
    (ht : TailDecay I hc D μ L)
    (ho : ∀ n, (C+M)*D.δ n ≤ ε) (he : ∀ n, loss C M L D.α * D.δ n ≤ ε) :
    Wiring.ResidualBound I D.α κ J (forcing I hc D F β E ω σ τ x) ε := by
  intro e b hb j
  let a := preceding b hb
  let s := Wiring.node w e a
  let t := Wiring.node w e b
  have hab : b.val = a.val+1 := preceding_step b hb
  have hst : Step s t := step_node hab
  have hu : D.δ (gen s) ≤ 1 := by rw [hδ]; exact Residual.delta_le_one hκ
  have hq := input_error I hc hx hα hδ s
  have h₁ := h e a b hab
  have h₂ := ordinary_estimate h₁ hq (ho _) j
  rw [forcing_step I hc D F β E ω σ τ x hab, width_eq I hc hδ, Data.scale]
  by_cases hj : j = I (kind e)
  · rw [ite_eq_left ((modeAt_internal_iff I hc t j).mpr hj)]
    exact h₂
  rw [ite_eq_right (mt (modeAt_internal_iff I hc t j).mp hj)]
  by_cases hs : chart s = chart t
  · exact exterior_estimate h₁ hs hM hL hα hμ hu hq (Nat.cast_nonneg (depth s))
      (Residual.receiving_depth hst) (he _) hj (input_external_error hc hx s j hj) (ht s j hj)
  · have hd := ((Residual.step_depth hst).2 hs).2
    rw [hd, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    exact h₂


/-- The threshold is chosen before the number of edges, waiting times,
trial input or actual duration of any local arc. -/
theorem eventually_residualBound (I : ∀ k, S k) (F : Maps S)
    (hκ : 0 < κ) (hα : 0 ≤ α) (hμ : α ≤ μ) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ {N : ℕ} {w : ℕ → ℕ}
      {kind : Wiring.Edge N → K} {hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val}
      {D : Data N w Pair} {β E : ℝ} {ω : Mode N → ℝ} {σ : ℕ → ℝ} {τ : Stops N w}
      {x : Table N w Pair}, D.α = α → D.δ = δ κ J → TailDecay I hc D μ L →
      x ∈ D.box → Comparisons I hc D F β E ω σ τ C M x →
      Wiring.ResidualBound I D.α κ J (forcing I hc D F β E ω σ τ x) ε := by
  have hloss : 0 ≤ loss C M L α := by unfold loss; positivity
  filter_upwards [Residual.uniform_small hκ (C+M) hε,
    Residual.uniform_small hκ (loss C M L α) hε] with J h₁ h₂
  intro N w kind hc D β E ω σ τ x ha hd ht hx h
  subst α
  refine h.residualBound hx hκ.le hM hL hα hμ hd ht ?_ ?_
  · intro n
    rw [hd]
    exact (mul_le_mul_of_nonneg_left
      (Residual.delta_antitone hκ.le (Nat.zero_le _)) (add_nonneg hC hM)).trans h₁
  · intro n
    rw [hd]
    exact (mul_le_mul_of_nonneg_left
      (Residual.delta_antitone hκ.le (Nat.zero_le _)) hloss).trans h₂

end Kirchhoff.Cascade.Trial.Active
