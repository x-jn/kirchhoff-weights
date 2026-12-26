module

public import Kirchhoff.Gevrey.ActiveInverse
public import Kirchhoff.Cascade.TrialCriterion

@[expose] public section

/-!
# Reindexing and variable exterior projections

Identify the solution on profile coordinates with its physical active
table for a common internal radius. Exterior lines need only be close to
the selected marked normals. They need not arise from a fixed transport.
-/

noncomputable section

namespace Kirchhoff.Gevrey.ActiveInverse

open Cascade Cascade.Trial Cascade.Trial.Active Cascade.MarkedFrames
open Cascade.Gluing (Pair)
open scoped Classical

variable {N : ℕ} {w : ℕ → ℕ} {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)]
    {kind : Wiring.Edge N → K} {ε b ρ η μ q : ℝ}
    (I : ∀ k, S k) (hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val)
    {L R : Wiring.Frames S} {A : Derivatives S} {d : Wiring.Ends kind S}
    {g : Wiring.Edge N → Pair} {r u : Wiring.Table w kind S}
    {D : Data N w Pair}

abbrev Boundary (N : ℕ) (w : ℕ → ℕ) :=
  Node N w → Mode N → Pair →L[ℝ] ℝ

def rowsOf (Φ : Boundary N w) : Wiring.Forms kind S :=
  fun e j => (Φ (right w e) (modeAt I hc (right w e) j),
              Φ (left w e) (modeAt I hc (left w e) j))

def targetsOf (D : Data N w Pair) (Φ : Boundary N w) : Wiring.Ends kind S :=
  fun e j => (-(rowsOf I hc Φ e j).1 (reference I hc D (right w e) j),
              -(rowsOf I hc Φ e j).2 (reference I hc D (left w e) j))

def SelectedOf (Φ : Boundary N w) (y : Table N w Pair) : Prop :=
  ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
    i.val ∉ supportAt (chart s) → Φ s i (y s i) = 0

def Close (p : HalfStay.Route) (Φ : Boundary N w) (η : ℝ) : Prop :=
  ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
    i.val ∉ supportAt (chart s) →
    ‖Φ s i - normal 1 (selected p s i)‖ ≤ η/8

theorem rowsOf_continuous : Continuous (rowsOf (w := w) I hc) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro j
  exact Continuous.prodMk ((continuous_apply _).comp (continuous_apply _))
    ((continuous_apply _).comp (continuous_apply _))

theorem targetsOf_continuous (D : Data N w Pair) :
    Continuous (targetsOf I hc D) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro j
  have h := (continuous_apply j).comp
    ((continuous_apply e).comp (rowsOf_continuous (w := w) I hc))
  exact Continuous.prodMk (h.fst.clm_apply continuous_const).neg
    (h.snd.clm_apply continuous_const).neg

variable {I} {Φ : Boundary N w} {P Q : Periods S} {p : HalfStay.Route}
    {ψ : Wiring.Forms kind S}

/-- The scalar lines give the projected rows in the local frames. -/
theorem Close.projectionGap (h : Close p Φ η)
    (hg : Geometry I hc P Q p w) (hp : Profiles A P Q μ)
    (hη : 0 < η) (hlm : ∀ k, Margin (P k) q η) (hrm : ∀ k, Margin (Q k) q η) :
    Wiring.ProjectionGap I (frames P) (frames Q) (rowsOf I hc Φ) (η/4) := by
  obtain ⟨_, hvl, hvr⟩ := selected_directions (w := w) (p := p) I hc
    hp.hyper_left hp.hyper_right hg.leftPeriod hg.rightPeriod
  intro e j hj
  have h₁ := h (left w e) (left_endpoint w e) _ (modeAt_active I hc _ j)
    (profileSlot_external _ _ hj)
  have h₂ := h (right w e) (right_endpoint w e) _ (modeAt_active I hc _ j)
    (profileSlot_external _ _ hj)
  rw [hvl e j hj] at h₁
  rw [hvr e j hj] at h₂
  obtain ⟨hlu,hls,_⟩ := (hp.hyper_left (kind e) j).endpoint .past
  obtain ⟨hrs,hru,_⟩ := (hp.hyper_right (kind e) j).endpoint .future
  have h₃ := projection hη hlu hls ((hlm _).2 j .past) h₁
  have h₄ := projection hη hrs hru ((hrm _).2 j .future) h₂
  simp only [frames, markFrame_first, markFrame_second]
  exact ⟨h₄.1,h₄.2,h₃⟩

theorem scale_eq (hδ : D.δ = fun _ => ε) (s : Node N w) (j : S (kind s.1)) :
    D.scale s (modeAt I hc s j) = ε *
      UniformInverse.Profile.weight D.α (Wiring.external I (kind s.1)) (Wiring.time s).val j := by
  rw [Data.scale,hδ,UniformInverse.Profile.weight,Wiring.depth_time]
  by_cases hj : j = I (kind s.1)
  · subst j
    simp [UniformInverse.Profile.exponent]
  · rw [ite_eq_right (mt (modeAt_internal_iff I hc s j).mp hj),
      UniformInverse.Profile.exponent, Wiring.external_other _ hj, ite_eq_left rfl]

theorem Solution.error (h : Solution I L R D.α ε A ψ d g r u)
    (hδ : D.δ = fun _ => ε) (s : Node N w) (i : Mode N)
    (hi : i.val ∈ activeAt (edge s)) (hne : i.val ≠ omitted s) :
    ‖corrected I hc D u s i - D.ref s i‖ ≤ D.scale s i := by
  obtain ⟨j,rfl⟩ := modeAt_covers I hc hi hne
  rw [corrected_apply,add_sub_cancel_left,scale_eq hc hδ]
  exact h.small s j

theorem Solution.exterior (h : Solution I L R D.α ε A ψ d g r u)
    (hδ : D.δ = fun _ => ε) (href : D.EndpointBounds)
    (s : Node N w) (hs : Endpoint s) (i : Mode N)
    (hi : i.val ∈ activeAt (edge s)) (he : i.val ∉ supportAt (chart s)) :
    ‖corrected I hc D u s i‖ ≤ 2 * D.scale s i := by
  rw [support_chart, Finset.mem_insert, Finset.mem_singleton, not_or] at he
  have hz := href s hs i hi he.1
  rw [ite_eq_right he.2, zero_sub, norm_neg] at hz
  rw [two_mul]
  exact (norm_le_norm_sub_add (corrected I hc D u s i) (D.ref s i)).trans
    (add_le_add (h.error hc hδ s i hi he.1) hz)

theorem Solution.activeBounds (h : Solution I L R D.α ε A ψ d (gap D) r u)
    (hδ : D.δ = fun _ => ε) (href : D.EndpointBounds)
    (hrad : ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
      i.val ∉ supportAt (chart s) → 2 * D.scale s i ≤ D.R i.val.1) :
    ActiveBounds D (corrected I hc D u) := by
  have hj : Joined I D u := h.joins
  exact ⟨corrected_zero I hc D u, hj.eq hc, h.error hc hδ,
    fun s hs i hi he => (h.exterior hc hδ href s hs i hi he).trans (hrad s hs i hi he)⟩

theorem Solution.selected (h : Solution I L R D.α ε A (rowsOf I hc Φ)
    (targetsOf I hc D Φ) g r u) : SelectedOf Φ (corrected I hc D u) := by
  intro s hs
  have aux (t : Node N w)
      (hh : ∀ j : S (kind t.1), j ≠ I (kind t.1) →
        Φ t (modeAt I hc t j) (Wiring.sample u t j) =
          -Φ t (modeAt I hc t j) (reference I hc D t j)) :
      ∀ i : Mode N, i.val ∈ activeAt (edge t) → i.val ∉ supportAt (chart t) →
        Φ t i (corrected I hc D u t i) = 0 := by
    intro i hi he
    have ho : i.val ≠ omitted t := fun e => he (by simp [support_chart,e])
    obtain ⟨j,rfl⟩ := modeAt_covers I hc hi ho
    have hj : j ≠ I (kind t.1) := fun e => he (by simp [support_chart,e])
    rw [corrected_apply, map_add, hh j hj]
    exact add_neg_cancel _
  rcases side_cases hs with hs' | hs'
  · rw [hs']
    apply aux
    intro j hj
    rw [show Wiring.sample u (left w s.1) = u s.1 (UniformInverse.first _ _) from
      Wiring.sample_node u s.1 _]
    exact (h.lines s.1 j hj).2
  · rw [hs']
    apply aux
    intro j hj
    rw [show Wiring.sample u (right w s.1) = u s.1 (UniformInverse.last _ _) from
      Wiring.sample_node u s.1 _]
    exact (h.lines s.1 j hj).1


/-- The truncated tails already have the exterior exponential weight
with coefficient b. This does not use a lower bound on the waits. -/
abbrev EndpointSmall (D : Data N w Pair) (b : ℝ) :=
  Residual.ReferenceDecay D D.α b

theorem EndpointSmall.endpoints (h : EndpointSmall D b) (hα : 0 ≤ D.α)
    (hδ : D.δ = fun _ => ε) (hb : 0 ≤ b) (hε : b ≤ ε) : D.EndpointBounds := by
  intro s hs i hi hn
  refine (h s hs i hi hn).trans ?_
  rw [Data.scale,depth_endpoint hs,hδ]
  split
  · exact (mul_le_of_le_one_right hb (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (Nat.cast_nonneg _)))).trans hε
  · exact mul_le_mul_of_nonneg_right hε (Real.exp_pos _).le

theorem EndpointSmall.jumps (h : EndpointSmall D b) (hα : 0 ≤ D.α)
    (hb : 0 ≤ b) (hρ : 2*b ≤ ρ) : Wiring.JumpBound 0 0 (gap D) ρ := by
  intro e f hef
  have aux (s : Node N w) (hs : Endpoint s) :
      ‖D.ref s (core s) - D.marked (chart s)‖ ≤ b := by
    have hx := h s hs (core s) (internal_active s) (internal_ne_omitted s)
    rw [ite_eq_left (show (core s).val = internal s from rfl),norm_sub_rev] at hx
    exact hx.trans (mul_le_of_le_one_right hb (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (Nat.cast_nonneg _))))
  have hj := side_join (w := w) hef
  have h₁ := aux (right w e) (right_endpoint w e)
  have h₂ := aux (left w f) (left_endpoint w f)
  rw [← core_join hj] at h₂
  rw [hj.chart_eq,norm_sub_rev] at h₁
  change ‖gap D (right w e).1‖ ≤ _
  rw [gap_eq hj,unitScale_zero,unitScale_zero,min_self,one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (D.marked (chart (left w f))) _).trans ?_
  exact (add_le_add h₂ h₁).trans ((two_mul b).symm.le.trans hρ)

theorem EndpointSmall.endBound (h : EndpointSmall D b)
    (hρ : b ≤ ρ) (hΦ : ∀ s i v, ‖Φ s i v‖ ≤ ‖v‖) :
    Wiring.EndBound I w D.α 0 0 (targetsOf I hc D Φ) ρ := by
  intro e j hj
  have aux (s : Node N w) (hs : Endpoint s) (j : S (kind s.1)) (hj : j ≠ I (kind s.1)) :
      |-Φ s (modeAt I hc s j) (reference I hc D s j)| ≤
        Wiring.width I D.α 0 0 kind s.1 (Wiring.time s).val j * ρ := by
    have he : (modeAt I hc s j).val ∉ supportAt (chart s) := profileSlot_external _ _ hj
    rw [support_chart, Finset.mem_insert, Finset.mem_singleton, not_or] at he
    have hx := h s hs _ (modeAt_active I hc s j) he.1
    rw [ite_eq_right he.2,zero_sub,norm_neg] at hx
    rw [← Real.norm_eq_abs, norm_neg,Wiring.width,unitScale_zero,one_mul,
      UniformInverse.Profile.weight,UniformInverse.Profile.exponent,Wiring.external_other _ hj,
      ite_eq_left rfl,Wiring.depth_time,depth_endpoint hs,mul_comm _ ρ]
    exact (hΦ _ _ _).trans (hx.trans (mul_le_mul_of_nonneg_right hρ (Real.exp_pos _).le))
  have hr := aux (right w e) (right_endpoint w e) j hj
  have hl := aux (left w e) (left_endpoint w e) j hj
  simp only [right,left,Wiring.time_node] at hr hl
  exact ⟨hr,hl⟩

end Kirchhoff.Gevrey.ActiveInverse
