module

public import Kirchhoff.Gevrey.ArcStabilityAlign
public import Kirchhoff.Gevrey.ArcStabilityScale

@[expose] public section

/-!
# Active equations for two arbitrary orbit steps

Two autonomous trajectories, possibly at different cutoffs, are compared
at their actual and ideal positive crossings in one common ordering.
-/

noncomputable section
namespace Kirchhoff.Gevrey.ArcStability

open Cascade Trial Set Modal ShortArcs
open Cascade.ReturnResidual (reorder)

variable {B : Box} {K : ℕ} {p : Pattern B K} {o o' : Orbit p}
  {s t : Node o.N o.w} {s' t' : Node o'.N o'.w}
  {ε ζ D δ L : ℝ}

abbrev coefficient (o : Orbit p) (s : Node o.N o.w) :=
  Duhamel.profile B.β B.E o.ω o.σ o.x s

abbrev nominalCoeff (o : Orbit p) (s : Node o.N o.w) (u : ℝ) :=
  Modal.coeff B.β (ideal o s u)

abbrev passive (o : Orbit p) (s : Node o.N o.w) :=
  Duhamel.positions B.β B.E o.ω o.σ o.x s

theorem single_left (o : Orbit p) (s : Node o.N o.w)
    (h : ScaleBounds B ε ζ o.J) (hζ : ζ ≤ ε) :
    Single B.β (size B) B.D ε (actualRate o s) (Far.idealRates p.freq B.a s)
      (actual o s) (ideal o s) (coefficient o s) (nominalCoeff o s) (passive o s) :=
  Single.of_trial (e := Equiv.refl ↥(activeModes s)) (η := Far.idealRates p.freq B.a s)
    (ρ := actualRate o s) (o.short.bounds s).estimates (fun _ => rfl)
    (size_rate B) (size_state B) (size_coeff B) (h.start.trans hζ) h.state

theorem single_right (he : edge s = edge s') (hR : o.R = o'.R)
    (h : ScaleBounds B ε ζ o'.J) (hζ : ζ ≤ ε) :
    Single B.β (size B) B.D ε (actualRate o s) (Far.idealRates p.freq B.a s)
      (fun u => reorder (align he) (actual o' s' u))
      (fun u => reorder (align he) (ideal o' s' u))
      (coefficient o' s') (nominalCoeff o' s') (passive o' s') := by
  have hx := (o'.short.bounds s').estimates
  rw [← align_ideal he p.freq B.a] at hx
  have hf := Single.of_trial (e := align he) (η := Far.idealRates p.freq B.a s)
    (ρ := actualRate o s) hx (align_rate he hR)
    (size_rate B) (size_state B) (size_coeff B) (h.start.trans hζ) h.state
  rw [align_ideal] at hf
  exact hf


structure Crossing (o : Orbit p) {s t : Node o.N o.w} (h : Step s t) (ε : ℝ) : Prop where
  duration : o.time s ∈ Icc 0 B.D
  nominal : p.nominal o.x s ∈ Icc 0 B.D
  hit : (actual o s (o.time s)).1 h.targetMark = 0
  ideal_hit : (ideal o s (p.nominal o.x s)).1 h.targetMark = 0
  close : |o.time s - p.nominal o.x s| ≤ ε
  velocity : normal B ≤ Far.idealRates p.freq B.a s h.targetMark *
    (ideal o s (p.nominal o.x s)).2 h.targetMark

theorem crossing (o : Orbit p) {s t : Node o.N o.w} (h : Step s t)
    (b : ScaleBounds B ε ζ o.J) : Crossing o h ε := by
  have hf := o.short.flight s t h
  have hw := (ShortFixed.pattern_reference p o.J o.R o.N o.w b.reference).1.window
    o.x o.mem s t h
  have he := (o.short.bounds s).estimates
  have ht : p.nominal o.x s ∈ Icc (p.nominal o.x s - B.d/2) (p.nominal o.x s + B.d/2) :=
    ⟨sub_le_self _ (half_pos B.hd).le, le_add_of_nonneg_right (half_pos B.hd).le⟩
  have hI : Icc (B.d/2) B.D ⊆ Icc 0 B.D := Icc_subset_Icc (half_pos B.hd).le le_rfl
  refine ⟨hI hf.duration, hI (hw.bounds ht), hf.zero, hw.zero, hf.time_error.trans b.time, ?_⟩
  have hη : B.L / 4 ≤ Far.idealRates p.freq B.a s h.targetMark := by
    have hr := (abs_le.mp ((he.hρη h.targetMark).trans b.rounding)).2
    linarith only [hr, he.hνρ h.targetMark]
  exact mul_le_mul hη (hw.velocity _ ht) B.hd.le ((by linarith [B.hL] : 0 ≤ B.L/4).trans hη)

theorem feedback_mono {c d X Y : ℝ → ℝ} {T : ℝ}
    (hf : Feedback T ζ D c d X Y) (hζ : ζ ≤ ε) (hD : 0 ≤ D) :
    Feedback T ε D c d X Y :=
  fun M hM hc u hu =>
    (hf M hM hc u hu).trans (mul_le_mul_of_nonneg_right hζ (add_nonneg hD hM))


/-- All the hypotheses of the continuous comparison in physical coordinates. -/
structure Joint (o o' : Orbit p) {s : Node o.N o.w} {s' : Node o'.N o'.w}
    (he : edge s = edge s') (ε D : ℝ) : Prop where
  left : Single B.β (size B) B.D ε (actualRate o s) (Far.idealRates p.freq B.a s)
    (actual o s) (ideal o s) (coefficient o s) (nominalCoeff o s) (passive o s)
  right : Single B.β (size B) B.D ε (actualRate o s) (Far.idealRates p.freq B.a s)
    (fun u => reorder (align he) (actual o' s' u))
    (fun u => reorder (align he) (ideal o' s' u))
    (coefficient o' s') (nominalCoeff o' s') (passive o' s')
  start : ‖actual o s 0 - reorder (align he) (actual o' s' 0)‖ ≤ size B * D
  lift : ‖actual o s 0 - reorder (align he) (actual o' s' 0) -
    (ideal o s 0 - reorder (align he) (ideal o' s' 0))‖ ≤ ε * D
  feedback : Feedback B.D ε D (coefficient o s) (coefficient o' s')
    (passive o s) (passive o' s')

theorem joint (a : Accuracy B L δ ε ζ)
    (b : ScaleBounds B ε ζ o.J) (b' : ScaleBounds B ε ζ o'.J)
    (hR : o.R = o'.R) (he : edge s = edge s') (hc : chart s = chart s')
    (hD : 0 ≤ D) (hd : ActiveDiff o o' s s' D)
    (hfb : Duhamel.Comparison B.β B.E B.D ζ D o.ω o'.ω o.σ o'.σ o.x o'.x s s') :
    Joint o o' he ε D := by
  obtain ⟨h₁,h₂⟩ := initial_comparison he hc hd hD (a.passive.trans a.unit) a.margin
    b.start b'.start hfb
  exact ⟨single_left o s b a.passive, single_right he hR b' a.passive,
    h₁.trans (mul_le_mul_of_nonneg_right (size_lift B) hD),
    h₂.trans (mul_le_mul_of_nonneg_right a.lift hD),
    feedback_mono hfb.feedback a.passive hD⟩


theorem Joint.coeff {he : edge s = edge s'} (j : Joint o o' he ε D)
    (a : Accuracy B L δ ε ζ) (hD : 0 ≤ D) (u : ℝ) (hu : u ∈ Icc 0 B.D) :
    |Modal.coeff B.β (o.arc s u) - Modal.coeff B.β (o'.arc s' u)| ≤ factor B L * D := by
  have h := j.left.comparison j.right (active_card_bound s) (size_one B) B.hD.le hD
    a.positive.le a.unit a.close j.start j.lift j.feedback hu
  exact h.coefficient.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hD)

theorem slot_le {ι : Type*} [Fintype ι] (z : State ι) (i : ι) :
    ‖Gluing.slot z i‖ ≤ ‖z‖ := by
  simpa only [Gluing.slot, Prod.norm_def, Real.norm_eq_abs, max_le_iff] using coords_le z i

theorem output_of_norm {he : edge s = edge s'} (h : Step s t) (h' : Step s' t')
    (ht : chart t = chart t')
    (hb : ‖actual o s (o.time s) - reorder (align he) (actual o' s' (o'.time s')) -
      (ideal o s (p.nominal o.x s) - reorder (align he) (ideal o' s' (p.nominal o'.x s')))‖ ≤
      δ * D)
    (i : ↥(activeModes s)) (i' : ↥(activeModes s')) (hi : i.val.val = i'.val.val)
    (hne : i.val ≠ markMode t) :
    ‖o.x t i.val - o'.x t' i'.val - (returned o s i - returned o' s' i')‖ ≤ δ * D := by
  have hne' : i'.val ≠ markMode t' := by
    intro hin
    apply hne
    apply Subtype.ext
    rw [hi, hin, markMode_val, markMode_val, omitted, omitted, ht]
  rw [← o.active s t h i.val ((mem_activeModes _ _).mp i.property) hne,
      ← o'.active s' t' h' i'.val ((mem_activeModes _ _).mp i'.property) hne']
  rw [← align_eq he hi]
  exact (slot_le _ i).trans hb


/-- After identifying the target sections by label, the two continuous
arcs give the same estimates at their respective event times. -/
theorem Joint.result {he : edge s = edge s'} (j : Joint o o' he ε D)
    (a : Accuracy B L δ ε ζ) (hD : 0 ≤ D)
    (h : Step s t) (h' : Step s' t') (ht : chart t = chart t')
    (h₁ : Crossing o h ε) (h₂ : Crossing o' h' ε)
    (hL : |p.nominal o.x s - p.nominal o'.x s'| ≤ L * D) :
    Result o o' s t s' t' (factor B L) δ D := by
  have hm := align_target he ht h h'
  have hf₂ : (reorder (align he) (actual o' s' (o'.time s'))).1 h.targetMark = 0 := by
    change (actual o' s' _).1 (align he h.targetMark) = 0
    rw [hm]
    exact h₂.hit
  have hg₂ : (reorder (align he) (ideal o' s' (p.nominal o'.x s'))).1 h.targetMark = 0 := by
    change (ideal o' s' _).1 (align he h.targetMark) = 0
    rw [hm]
    exact h₂.ideal_hit
  obtain ⟨hd,ho⟩ := EventDiff.arc_stopped (size_one B) B.hD.le (normal_pos B)
    j.left j.right (active_card_bound s) hD a.positive.le a.unit a.close a.tangent
    j.start j.lift j.feedback h₁.duration h₂.duration h₁.nominal h₂.nominal h₁.hit hf₂
    h₁.ideal_hit hg₂ h₁.close h₂.close hL h₁.velocity
  have hₐ := mul_le_mul_of_nonneg_right (a.hit.trans (min_le_left ..)) hD
  have hᵦ := mul_le_mul_of_nonneg_right (a.hit.trans (min_le_right ..)) hD
  refine ⟨j.coeff a hD, ?_, hd.trans hₐ, output_of_norm h h' ht (ho.trans hₐ)⟩
  rw [← sub_add_cancel (o.time s - o'.time s') (p.nominal o.x s - p.nominal o'.x s')]
  refine (abs_add_le ..).trans ((add_le_add (hd.trans hᵦ) hL).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right
    ((add_le_add le_rfl (le_abs_self L)).trans (le_max_right ..)) hD

#print axioms pair_stability
#print axioms joint
#print axioms Joint.result

end Kirchhoff.Gevrey.ArcStability
