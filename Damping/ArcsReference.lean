module

public import Damping.ArcsRadius
public import Damping.ArcsChart
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Launching and stopping near an undamped reference crossing

Only the reference trajectory and quantitative bounds at its two
marks are required. The actual and ideal nearby trajectories are
constructed separately on the entire common time interval.
-/

noncomputable section

namespace Damping.Arcs

open Set Filter Kirchhoff
open scoped ContDiff Topology

variable {ι : Type*} {B A : Finset ι}
  {β H T r E E' σ m ε D τ u κ ν : ℝ} {W L ρ d η e : ι → ℝ}
  {P Q x v y w f g : ι → ℝ → ℝ} {i l : A}
  {a b : Modal.Mark.Chart ↥A}

theorem Aligned.enlarge {c q : ℝ → ℝ}
    (h : Aligned A T ε ρ d η e c q x v y w)
    (he : ε ≤ D) : Aligned A T D ρ d η e c q x v y w :=
  ⟨h.nonneg.trans he, fun j hj => (h.freq j hj).trans he,
    fun j hj => (h.drag j hj).trans he, fun j hj => (h.initial j hj).trans he,
    fun t ht => (h.offset t ht).trans he⟩

def alignSize (β E m H T ε D : ℝ) :=
  entrySize β E m * (ε + D) + ε + freezeFactor H T * ε

variable [DecidableEq ι]

structure Reference (A : Finset ι) (β H T E σ m τ u κ ν : ℝ)
    (η : ι → ℝ) (f g : ι → ℝ → ℝ) (i l : A) (b : Modal.Mark.Chart ↥A) : Prop where
  ideal : Bounded A β H T 0 0 η 0 f g
  initial : sample A f g 0 = start i σ β E b
  margin : 2*m^2 ≤ Modal.Mark.margin β E 0 0 i b
  gate : Gate T τ u κ ν
  zero : f l.val τ = 0
  speed : 3 * ν ≤ κ * (η l.val * g l.val τ)
  width : ceiling H * activeSpeed (ceiling H) T * u ≤ ν

structure Room (β E m H T ε D u ν : ℝ) : Prop where
  positive : 0 < D
  one : D ≤ 1
  root : rootRadius β E * D ≤ m^2
  small : activePair (ceiling H) T * alignSize β E m H T ε D < ν * u
  speed : speedError (ceiling H) T * alignSize β E m H T ε D ≤ ν


theorem Band.freq (p : Band B A β H T r W L ρ d η)
    (j : ι) (hj : j ∈ A) : |ρ j| ≤ H := by
  simpa only [p.active j hj, mul_one] using p.weight.freq j (Finset.subset_union_right hj)

theorem Band.damp (p : Band B A β H T r W L ρ d η)
    (j : ι) (hj : j ∈ A) : d j ≤ r := by
  simpa only [p.active j hj, mul_one] using p.weight.damp j (Finset.subset_union_right hj)

theorem Reference.near (h : Reference A β H T E σ m τ u κ ν η f g i l b)
    (p : Band B A β H T r W L ρ d η)
    (s : Slice B W β H T r E E' σ m ε P Q)
    (o : Room β E m H T ε D u ν)
    (hd : ∀ j, j ≠ i → ‖a j - b j‖ ≤ D) :
    m^2 ≤ Modal.Mark.margin β E 0 0 i a :=
  margin_positive (by simpa using p.card) p.window.beta.le s.reference o.positive.le
    o.one h.margin o.root hd

theorem Reference.initial_gap (h : Reference A β H T E σ m τ u κ ν η f g i l b)
    (p : Band B A β H T r W L ρ d η)
    (s : Slice B W β H T r E E' σ m ε P Q)
    (o : Room β E m H T ε D u ν)
    (hd : ∀ j, j ≠ i → ‖a j - b j‖ ≤ D)
    (v₀ : StartAt B A β H T r E E' σ W ρ d η P Q x v y w i a) :
    ‖sample A x v 0 - sample A f g 0‖ ≤ entrySize β E m * (ε + D) ∧
    ‖sample A y w 0 - sample A f g 0‖ ≤ entrySize β E m * D := by
  have ha := h.near p s o hd
  have hb : m^2 ≤ Modal.Mark.margin β E 0 0 i b := by linarith [h.margin,sq_nonneg m]
  obtain ⟨_,hx,hv⟩ := s.bounds p
  have he := section_entry (by simpa using p.card) s.sign p.window.beta.le s.reference
    s.margin o.positive.le s.one s.small ha hb hd hx hv
  rw [v₀.lift, v₀.model, h.initial, mul_add]
  exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he.fit he.gap'),
    he.gap'⟩


theorem Reference.aligned (h : Reference A β H T E σ m τ u κ ν η f g i l b)
    (p : Band B A β H T r W L ρ d η)
    (s : Slice B W β H T r E E' σ m ε P Q)
    (o : Room β E m H T ε D u ν)
    (hd : ∀ j, j ≠ i → ‖a j - b j‖ ≤ D)
    (v₀ : StartAt B A β H T r E E' σ W ρ d η P Q x v y w i a) :
    Aligned A T (alignSize β E m H T ε D) ρ d η 0 (stiffness (B ∪ A) β x)
      (stiffness A β f) x v f g ∧
    Aligned A T (alignSize β E m H T ε D) η 0 η 0 (stiffness A β y)
      (stiffness A β f) y w f g := by
  obtain ⟨h₁,h₂⟩ := h.initial_gap p s o hd v₀
  obtain ⟨hr,hx,_⟩ := s.bounds p
  have hε := p.window.scale.trans hr
  have hF := zero_le_one.trans (freezeFactor_ge H p.window.time)
  have hb : |stiffness B β x 0 - β| ≤ ε := by
    rw [stiffness, add_sub_cancel_left, (fixed_masses v₀.fixed).1]
    exact hx
  have hA := v₀.actual.reference_aligned p.disjoint p.slow p.approx p.damp
    ((norm_nonneg _).trans h₁) (sample_deviation h₁) β
  have hB := ideal_aligned (β := β) (β' := β)
    (by simpa using ((norm_nonneg _).trans h₂)) ((norm_nonneg _).trans h₂)
    (sample_deviation h₂) η T
  refine ⟨hA.enlarge (add_le_add (add_le_add le_rfl hb) (mul_le_mul_of_nonneg_left hr hF)),
    hB.enlarge ?_⟩
  have hz := zero_le_one.trans (entrySize_bounds p.window.beta.le s.reference s.margin).1
  unfold alignSize
  rw [mul_add]
  linarith only [mul_nonneg hz hε, hε, mul_nonneg hF hε]

theorem Reference.stop (h : Reference A β H T E σ m τ u κ ν η f g i l b)
    (p : Band B A β H T r W L ρ d η)
    (s : Slice B W β H T r E E' σ m ε P Q)
    (o : Room β E m H T ε D u ν)
    (hd : ∀ j, j ≠ i → ‖a j - b j‖ ≤ D)
    (v₀ : StartAt B A β H T r E E' σ W ρ d η P Q x v y w i a) :
    ∃ t S, StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l a t S ∧
      |t-τ| ≤ activePair (ceiling H) T * alignSize β E m H T ε D / ν ∧
      |S-τ| ≤ activePair (ceiling H) T * alignSize β E m H T ε D / ν := by
  obtain ⟨h₁,h₂⟩ := h.aligned p s o hd v₀
  have hr := h.ideal.ideal_active p.card
  obtain ⟨t,ht,ht'⟩ := h₁.hit (v₀.actual.active Finset.subset_union_right p.card p.freq)
    hr l.property h.gate h.zero h.speed h.width o.small o.speed
  obtain ⟨S,hS,hS'⟩ := h₂.hit (v₀.ideal.ideal_active p.card)
    hr l.property h.gate h.zero h.speed h.width o.small o.speed
  exact ⟨t,S,⟨v₀,ht,hS⟩,ht',hS'⟩


theorem Reference.exists_stop (h : Reference A β H T E σ m τ u κ ν η f g i l b)
    (p : Band B A β H T r W L ρ d η)
    (s : Slice B W β H T r E E' σ m ε P Q)
    (o : Room β E m H T ε D u ν)
    (hd : ∀ j, j ≠ i → ‖a j - b j‖ ≤ D) :
    ∃ x v y w t S,
      StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l a t S ∧
      energy (B ∪ A) β x v 0 = E' ∧ energy A β y w 0 = E ∧
      (∀ j ∉ B ∪ A, x j = 0 ∧ v j = 0) ∧ (∀ j ∉ A, y j = 0 ∧ w j = 0) := by
  obtain ⟨x,v,y,w,hs,hx,hy,hz,hn⟩ := s.launch p (h.near p s o hd)
  obtain ⟨t,S,hstop,_⟩ := h.stop p s o hd hs
  exact ⟨x,v,y,w,t,S,hstop,hx,hy,hz,hn⟩

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {χ : Z → Modal.Mark.Chart ↥A} {z : Z}

omit [DecidableEq ι] [NormedSpace ℝ Z] in
theorem chart_neighborhood (hχ : ContinuousAt χ z)
    (hd : ∀ j, j ≠ i → ‖χ z j - b j‖ < D) :
    ∀ᶠ q in 𝓝 z, ∀ j, j ≠ i → ‖χ q j - b j‖ ≤ D := by
  apply eventually_all.mpr
  intro j
  by_cases hj : j = i
  · exact Eventually.of_forall fun _ hh => (hh hj).elim
  have hc : ContinuousAt (fun q => ‖χ q j - b j‖) z :=
    (((continuous_apply j).continuousAt.comp hχ).sub continuousAt_const).norm
  filter_upwards [hc.eventually (Iio_mem_nhds (hd j hj))] with q hq
  exact fun _ => le_of_lt hq


theorem Reference.family (h : Reference A β H T E σ m τ u κ ν η f g i l b)
    (p : Band B A β H T r W L ρ d η)
    (s : Slice B W β H T r E E' σ m ε P Q)
    (o : Room β E m H T ε D u ν)
    (hχ : ContDiffAt ℝ ∞ χ z) (hd : ∀ j, j ≠ i → ‖χ z j - b j‖ < D) :
    ∃ X V Y U t S,
      Family B A β H T r E E' σ m ε τ u κ ν W L ρ d η P Q i l χ z X V Y U t S := by
  have hex (q : Z) : ∃ x v y w t S, (∀ j, j ≠ i → ‖χ q j - b j‖ ≤ D) →
      StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l (χ q) t S := by
    by_cases hh : ∀ j, j ≠ i → ‖χ q j - b j‖ ≤ D
    · obtain ⟨x,v,y,w,t,S,ha,_⟩ := h.exists_stop p s o hh
      exact ⟨x,v,y,w,t,S,fun _ => ha⟩
    · exact ⟨0,0,0,0,0,0,fun hu => (hh hu).elim⟩
  choose X V Y U t S hh using hex
  refine ⟨X,V,Y,U,t,S,p,s,hχ,?_⟩
  filter_upwards [chart_neighborhood hχ.continuousAt hd] with q hq
  exact ⟨h.near p s o hq, hh q hq⟩

end Damping.Arcs
