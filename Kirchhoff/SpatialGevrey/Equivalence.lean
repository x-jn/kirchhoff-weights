module

public import Kirchhoff.SpatialGevrey.Inverse

@[expose] public section

/-!
# The Dirichlet Gevrey criterion

For real L² data both the positive-radius and the every-radius
spectral conditions have their spatial descriptions. In the reverse
direction a derivative bound on the closed interval suffices. In the
forward direction the same two representatives work on the entire line.
-/

noncomputable section
namespace Kirchhoff.SpatialGevrey

open MeasureTheory Real Set Filter
open scoped ContDiff

/-- Fixed representative independent of the radius and the Gevrey order. -/
def canonical (f : ℝ → ℝ) := sineSeries (coeff f)

/-- An interval representative with all even endpoint jets zero. -/
def Segment (s D : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ F, F =ᵐ[stringMeasure] f ∧ OnSegment s D F

/-- A smooth odd periodic representative with the derivative estimates on ℝ. -/
def Periodic (s D : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ F, Extension f F ∧ Bounds s D univ F

variable {q v f : ℝ → ℝ} {b s r D : ℝ}

theorem Periodic.segment (h : Periodic s D f) : Segment s D f := by
  obtain ⟨F,hF,hb⟩ := h
  exact ⟨F,hF.agrees,hF.onSegment hb⟩

theorem Segment.decay (h : Segment s (b^s) f) (hs : 1 ≤ s) (hb : 0 < b) :
    Decay s (log 2 / (2*b)) (coeff f) := by
  obtain ⟨F,hF,hb'⟩ := h
  rw [← coeff_ae hF]
  exact hb'.decay hs hb

theorem Decay.representative (h : Decay s r (coeff f)) (hs : 0 < s) (hr : 0 < r)
    (hf : MemLp f 2 stringMeasure) :
    Extension f (canonical f) :=
  Moments.extension hf (h.moment_sum hs hr)

theorem Decay.periodic (h : Decay s r (coeff f)) (hs : 0 < s) (hr : 0 < r)
    (hf : MemLp f 2 stringMeasure) (hb : 0 < b) (hbr : s / b < r) :
    Periodic s (b^s) f :=
  ⟨canonical f,h.representative hs hr hf,h.bounds hs hr hb hbr⟩

theorem positive_periodic (hs : 1 ≤ s) (hq : MemLp q 2 stringMeasure)
    (hv : MemLp v 2 stringMeasure) (h : ∃ r > 0, GevreyData s r q v) :
    ∃ D > 0, Periodic s D q ∧ Periodic s D v := by
  obtain ⟨r,hr,h⟩ := h
  have hs' := zero_lt_one.trans_le hs
  let b := 2*s/r
  have hb : 0 < b := by unfold b; positivity
  have hl : s/b < r := by
    rw [div_lt_iff₀ hb, show r*b = 2*s from mul_div_cancel₀ _ hr.ne']
    linarith only [hs']
  obtain ⟨A,B⟩ := decay_of_data h
  exact ⟨b ^ s, rpow_pos_of_pos hb s,A.periodic hs' hr hq hb hl,B.periodic hs' hr hv hb hl⟩

theorem positive_segment (hs : 1 ≤ s)
    (h : ∃ D > 0, Segment s D q ∧ Segment s D v) :
    ∃ r > 0, GevreyData s r q v := by
  obtain ⟨D,hD,hq,hv⟩ := h
  have hs' := zero_lt_one.trans_le hs
  let b := D ^ (1/s : ℝ)
  have hb : 0 < b := rpow_pos_of_pos hD _
  have he : b ^ s = D := by rw [show b = D ^ (1/s:ℝ) by rfl, one_div, rpow_inv_rpow hD.le hs'.ne']
  rw [← he] at hq hv
  have hr : 0 < log 2 / (2*b) := div_pos (Real.log_pos (by norm_num)) (by positivity)
  exact ⟨_, half_pos hr, data_of_decay hs' (half_lt_self hr) (hq.decay hs hb) (hv.decay hs hb)⟩

/-- Equation (8.7), with the derivative condition imposed only from inside [0,π]. -/
theorem positive_iff (hs : 1 ≤ s) (hq : MemLp q 2 stringMeasure)
    (hv : MemLp v 2 stringMeasure) :
    (∃ r > 0, GevreyData s r q v) ↔ ∃ D > 0, Segment s D q ∧ Segment s D v := by
  refine ⟨fun h => ?_,positive_segment hs⟩
  obtain ⟨D,hD,hQ,hV⟩ := positive_periodic hs hq hv h
  exact ⟨D,hD,hQ.segment,hV.segment⟩

/-- Equivalent odd periodic description of the same positive-radius space. -/
theorem positive_periodic_iff (hs : 1 ≤ s) (hq : MemLp q 2 stringMeasure)
    (hv : MemLp v 2 stringMeasure) :
    (∃ r > 0, GevreyData s r q v) ↔ ∃ D > 0, Periodic s D q ∧ Periodic s D v := by
  refine ⟨positive_periodic hs hq hv, ?_⟩
  rintro ⟨D,hD,hQ,hV⟩
  exact positive_segment hs ⟨D,hD,hQ.segment,hV.segment⟩

/-- Beurling bounds for one specified representative at all bases. -/
def AllBases (s : ℝ) (f : ℝ → ℝ) : Prop :=
  Extension f (canonical f) ∧ ∀ D > 0, Bounds s D univ (canonical f)

theorem all_bases (hs : 0 < s) (hf : MemLp f 2 stringMeasure)
    (h : ∀ r > 0, Decay s r (coeff f)) : AllBases s f := by
  refine ⟨(h 1 zero_lt_one).representative hs zero_lt_one hf,fun D hD => ?_⟩
  let b := D ^ (1/s:ℝ)
  have hb : 0 < b := rpow_pos_of_pos hD _
  have he : b ^ s = D := by rw [show b = D ^ (1/s:ℝ) by rfl, one_div, rpow_inv_rpow hD.le hs.ne']
  let r := s/b + 1
  have hr : 0 < r := by unfold r; positivity
  have hl : s/b < r := lt_add_one _
  exact he ▸ (h r hr).bounds hs hr hb hl

theorem every_segment (hs : 1 ≤ s) (h : ∀ D > 0, Segment s D q ∧ Segment s D v) :
    ∀ r > 0, GevreyData s r q v := by
  intro r hr
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  let b := log 2 / (4*r)
  have hb : 0 < b := div_pos hl (by positivity)
  have hbr : r < log 2 / (2*b) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2*b)]
    have he : r * (2*b) = log 2 / 2 := by unfold b; field_simp; ring
    exact he.trans_lt (half_lt_self hl)
  obtain ⟨A,B⟩ := h (b^s) (rpow_pos_of_pos hb _)
  exact data_of_decay (zero_lt_one.trans_le hs) hbr (A.decay hs hb) (B.decay hs hb)

/-- The quantifier for the spatial base is universal if the spectral radius is infinite. -/
theorem every_iff (hs : 1 ≤ s) (hq : MemLp q 2 stringMeasure)
    (hv : MemLp v 2 stringMeasure) :
    (∀ r > 0, GevreyData s r q v) ↔ AllBases s q ∧ AllBases s v := by
  constructor
  · intro h
    have hs' := zero_lt_one.trans_le hs
    exact ⟨all_bases hs' hq (fun r hr => (decay_of_data (h r hr)).1),
      all_bases hs' hv (fun r hr => (decay_of_data (h r hr)).2)⟩
  · rintro ⟨⟨A,hA⟩,B,hB⟩
    exact every_segment hs (fun D hD =>
      ⟨⟨_,A.agrees,A.onSegment (hA D hD)⟩,⟨_,B.agrees,B.onSegment (hB D hD)⟩⟩)

theorem every_segment_iff (hs : 1 ≤ s) (hq : MemLp q 2 stringMeasure)
    (hv : MemLp v 2 stringMeasure) :
    (∀ r > 0, GevreyData s r q v) ↔ ∀ D > 0, Segment s D q ∧ Segment s D v := by
  refine ⟨fun h => ?_, every_segment hs⟩
  obtain ⟨⟨A,hA⟩,B,hB⟩ := (every_iff hs hq hv).mp h
  exact fun D hD =>
    ⟨⟨_,A.agrees,A.onSegment (hA D hD)⟩,⟨_,B.agrees,B.onSegment (hB D hD)⟩⟩

#print axioms positive_iff
#print axioms positive_periodic_iff
#print axioms every_iff
#print axioms every_segment_iff

end Kirchhoff.SpatialGevrey
