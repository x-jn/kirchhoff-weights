module

public import Damping.ArcsReference
public import Damping.ArcsDerivative

@[expose] public section

/-!
# Choosing the radius uniformly in the support

All choices use the fixed energy and time bounds, the low root
margin and the window at the reference event. The cutoff on the
relative frequencies and damping is imposed only after this choice.
-/

noncomputable section

namespace Damping.Arcs

open Set Filter Kirchhoff
open scoped Topology ContDiff

structure Allowance (β E m H T u ν δ ε : ℝ) : Prop where
  gap : E + δ < H
  scale : 2*δ < 1
  passive : boost H T * (ceiling H * δ) < 1
  one : ε < 1
  root : (β+E+3)*ε < m^2/2
  chart : rootRadius β E * (2*δ) < m^2
  small : activePair (ceiling H) T * alignSize β E m H T ε (2*δ) < ν*u
  speed : speedError (ceiling H) T * alignSize β E m H T ε (2*δ) < ν
  mixed : sweepRadius H T ν β E m * ε < ν/2

structure Radius (β E m H T u ν δ : ℝ) : Prop where
  pos : 0 < δ
  small : ∀ ε ∈ Icc 0 (3 * δ), Allowance β E m H T u ν δ ε

variable {β E E' m H T u ν δ ε σ τ κ r : ℝ}

theorem Allowance.room (h : Allowance β E m H T u ν δ ε) (hδ : 0 < δ) :
    Room β E m H T ε (2 * δ) u ν :=
  ⟨by positivity, h.scale.le, h.chart.le, h.small, h.speed.le⟩

private theorem small_at_zero (f : ℝ × ℝ → ℝ) {a : ℝ}
    (hf : Continuous f) (ha : f 0 < a) : ∀ᶠ z in 𝓝 0, f z < a :=
  hf.continuousAt.eventually (Iio_mem_nhds ha)


theorem allowance_near (β T : ℝ) (hE : E < H) (hm : 0 < m)
    (hu : 0 < u) (hν : 0 < ν) : ∀ᶠ z : ℝ × ℝ in 𝓝 0,
    Allowance β E m H T u ν z.1 z.2 := by
  have h₁ := small_at_zero (a := H) (fun z => E + z.1) (by fun_prop) (by simpa using hE)
  have h₂ := small_at_zero (a := 1) (fun z => 2*z.1) (by fun_prop) (by simp)
  have h₃ := small_at_zero (a := 1) (fun z => boost H T * (ceiling H * z.1))
    (by fun_prop) (by simp)
  have h₄ := small_at_zero (a := 1) (fun z => z.2) (by fun_prop) (by simp)
  have h₅ := small_at_zero (a := m^2/2) (fun z => (β+E+3)*z.2)
    (by fun_prop) (by simpa using half_pos (sq_pos_of_pos hm))
  have h₆ := small_at_zero (a := m^2) (fun z => rootRadius β E * (2*z.1))
    (by fun_prop) (by simpa using sq_pos_of_pos hm)
  have h₇ := small_at_zero (a := ν*u) (fun z => activePair (ceiling H) T *
    alignSize β E m H T z.2 (2*z.1)) (by unfold alignSize; fun_prop)
    (by simpa [alignSize] using mul_pos hν hu)
  have h₈ := small_at_zero (a := ν) (fun z => speedError (ceiling H) T *
    alignSize β E m H T z.2 (2*z.1)) (by unfold alignSize; fun_prop)
    (by simpa [alignSize] using hν)
  have h₉ := small_at_zero (a := ν/2) (fun z => sweepRadius H T ν β E m * z.2)
    (by fun_prop) (by simpa using half_pos hν)
  filter_upwards [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉] with z a b c d e f g h i
  exact ⟨a,b,c,d,e,f,g,h,i⟩

theorem radius_exists (β T : ℝ) (hE : E < H) (hm : 0 < m) (hu : 0 < u) (hν : 0 < ν) :
    ∃ δ₀ > (0:ℝ), ∀ δ ∈ Ioc 0 δ₀, Radius β E m H T u ν δ := by
  obtain ⟨a,ha,hh⟩ := Metric.eventually_nhds_iff.mp (allowance_near β T hE hm hu hν)
  refine ⟨a/4, by positivity, ?_⟩
  intro δ hδ
  refine ⟨hδ.1, ?_⟩
  intro ε he
  apply hh (y := (δ, ε))
  rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hδ.1, abs_of_nonneg he.1]
  exact max_lt (by linarith [hδ.2]) (by linarith [hδ.2, he.2])


variable {ι : Type*} {B A : Finset ι} {W L ρ d η : ι → ℝ}
  {P Q x v y w : ι → ℝ → ℝ} {i l : A} {a b : Modal.Mark.Chart ↥A}

def inputFourth (B : Finset ι) (W : ι → ℝ) (P Q : ι → ℝ → ℝ) :=
  quadratic B (fun j => W j ^ 2) P Q

/-- The chart condition omits the missing coordinate i. -/
structure Near (B A : Finset ι) (W : ι → ℝ) (P Q : ι → ℝ → ℝ) (E E' r δ : ℝ)
    (i : A) (a b : Modal.Mark.Chart ↥A) : Prop where
  rate : r ≤ δ
  energy : |E'-E| ≤ δ
  moment : inputFourth B W P Q ≤ δ^2
  active : ∀ j, j ≠ i → ‖a j - b j‖ ≤ δ

theorem Radius.one (h : Radius β E m H T u ν δ) : δ ≤ 1 := by
  have ht := h.pos
  have hh := (h.small 0 ⟨le_rfl, by positivity⟩).scale
  linarith

theorem Near.quadratic_le (h : Near B A W P Q E E' r δ i a b)
    (hW : ∀ j ∈ B, 1 ≤ W j) (hδ : δ ≤ 1) :
    quadratic B W P Q ≤ δ := by
  refine le_trans ?_ (h.moment.trans ?_)
  · exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (le_self_pow₀ (hW j hj) (by decide : (2:ℕ) ≠ 0)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · have hδ₀ := (abs_nonneg _).trans h.energy
    rw [sq]
    exact mul_le_of_le_one_right hδ₀ hδ

theorem Near.input (h : Near B A W P Q E E' r δ i a b)
    (hW : ∀ j ∈ B, 1 ≤ W j) (hr : 0 ≤ r) (hδ : δ ≤ 1) :
    inputError B W P Q r E E' ∈ Icc 0 (3*δ) := by
  have hQ := h.quadratic_le hW hδ
  have hQ₀ := (add_nonneg (mass_nonneg B P 0) (mass_nonneg B Q 0)).trans
    (quadratic_mass hW P Q)
  unfold inputError
  exact ⟨add_nonneg (add_nonneg hr (abs_nonneg _)) hQ₀,
    by linarith only [h.rate,h.energy,hQ]⟩

variable [DecidableEq ι]

theorem Near.slice (h : Near B A W P Q E E' r δ i a b)
    (p : Band B A β H T r W L ρ d η) (hσ : |σ| = 1) (hE : 0 ≤ E) (hm : 0 < m)
    (hδ : Radius β E m H T u ν δ) :
    Slice B W β H T r E E' σ m (inputError B W P Q r E E') P Q := by
  have hz := hδ.small _ (h.input p.lower p.window.scale hδ.one)
  have he := hδ.pos
  refine ⟨hσ,hE,hm,by linarith [hz.gap],?_,?_,le_rfl,hz.one.le,hz.root.le⟩
  · linarith only [hz.gap, (abs_le.mp h.energy).2]
  · have hc := p.window.pos.le.trans (ceiling_ge p.window.pos.le)
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.quadratic_le p.lower hδ.one) hc)
      (by unfold boost; positivity)).trans hz.passive.le


theorem Near.room (h : Near B A W P Q E E' r δ i a b)
    (p : Band B A β H T r W L ρ d η) (hδ : Radius β E m H T u ν δ) :
    Room β E m H T (inputError B W P Q r E E') (2 * δ) u ν :=
  (hδ.small _ (h.input p.lower p.window.scale hδ.one)).room hδ.pos

theorem Near.mixed (h : Near B A W P Q E E' r δ i a b)
    (p : Band B A β H T r W L ρ d η) (hδ : Radius β E m H T u ν δ) :
    sweepRadius H T ν β E m * inputError B W P Q r E E' ≤ ν/2 :=
  (hδ.small _ (h.input p.lower p.window.scale hδ.one)).mixed.le

theorem Near.stop (h : Near B A W P Q E E' r δ i a b)
    (p : Band B A β H T r W L ρ d η) (hσ : |σ| = 1) (hE : 0 ≤ E) (hm : 0 < m)
    (hδ : Radius β E m H T u ν δ)
    (h₀ : Reference A β H T E σ m τ u κ ν η x v i l b) :
    ∃ X V Y U t S,
      StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q X V Y U i l a t S ∧
      Arcs.energy (B ∪ A) β X V 0 = E' ∧ Arcs.energy A β Y U 0 = E ∧
      (∀ j ∉ B ∪ A, X j = 0 ∧ V j = 0) ∧ (∀ j ∉ A, Y j = 0 ∧ U j = 0) :=
  h₀.exists_stop p (h.slice p hσ hE hm hδ) (h.room p hδ)
    (fun j hj => (h.active j hj).trans (by linarith [hδ.pos]))


theorem Near.family {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {χ : Z → Modal.Mark.Chart ↥A} {z : Z}
    (h : Near B A W P Q E E' r δ i (χ z) b)
    (p : Band B A β H T r W L ρ d η) (hσ : |σ| = 1) (hE : 0 ≤ E) (hm : 0 < m)
    (hδ : Radius β E m H T u ν δ)
    (h₀ : Reference A β H T E σ m τ u κ ν η x v i l b) (hχ : ContDiffAt ℝ ∞ χ z) :
    ∃ X V Y U t S,
      Family B A β H T r E E' σ m (inputError B W P Q r E E') τ u κ ν W L ρ d η P Q
        i l χ z X V Y U t S :=
  h₀.family p (h.slice p hσ hE hm hδ) (h.room p hδ) hχ
    (fun j hj => (h.active j hj).trans_lt (by linarith [hδ.pos]))

end Damping.Arcs
