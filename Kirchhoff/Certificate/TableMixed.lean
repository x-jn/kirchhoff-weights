module

public import Kirchhoff.Certificate.Nodes
public import Kirchhoff.Certificate.TableChecks
public import Kirchhoff.Dynamics.Mixed

@[expose] public section

/-!
# Real mixed-coordinate tests on all edges

The integer tests use a single scale for the six projected intervals.
We divide by that positive scale and by the positive rectangle radius
here, once, for an arbitrary edge. The bounds in this file apply before
taking the supremum over any path.
-/

noncomputable section

namespace Kirchhoff.Certificate.Table

open Itinerary

def rate : ℝ := 231 / 250

namespace Projected

def lower (p : Projected) : ℝ := (p.low : ℝ) / p.den
def upper (p : Projected) : ℝ := (p.high : ℝ) / p.den
def sign (p : Projected) : ℝ := p.a.sgn
def right (p : Projected) : ℝ := (p.b.mag : ℝ) / p.den
def left (p : Projected) : ℝ := (p.c.mag : ℝ) / p.den
def bottom (p : Projected) : ℝ := (p.d.mag : ℝ) / p.den
def fstErr (p : Projected) : ℝ := (p.e.mag : ℝ) / p.den
def sndErr (p : Projected) : ℝ := (p.f.mag : ℝ) / p.den

end Projected

/-- Strict row tests including the two Appendix B pivots, in positive
diagonal coordinates. Here `m` is the upper absolute bound and `l` the lower. -/
structure StrictTests (R γ l m b c d e f : ℝ) : Prop where
  original : (e / R + 1 + b) / l < γ
  vertical : f / R + c + d < γ
  extreme : (m - l + 1 + b + e / R) / m < γ
  midpoint : (m - l + 2 * (1 + b) + 2 * e / R) / (m + l) < γ

private theorem cancel {q r s l m b c d e f : ℝ}
    (hq : 0 < q) (hr : 0 < r) (_hs : 0 < s) (hl : 0 < l) (hm : 0 < m)
    (h₁ : 250 * ((q + b) * r + e * s) < 231 * l * r)
    (h₂ : 250 * ((c + d) * r + f * s) < 231 * q * r)
    (h₃ : 250 * ((m - l + q + b) * r + e * s) < 231 * m * r)
    (h₄ : 250 * ((m - l + 2 * (q + b)) * r + 2 * e * s) < 231 * (m + l) * r) :
    StrictTests (r / s) rate (l / q) (m / q) (b / q) (c / q) (d / q) (e / q) (f / q) := by
  unfold rate
  constructor
  · field_simp
    linarith only [h₁]
  · field_simp
    linarith only [h₂]
  · field_simp
    linarith only [h₃]
  · rw [← add_div]
    field_simp
    linarith only [h₄]

namespace Passed

variable {p : Projected} (h : Passed p)
include h

theorem den_pos : (0 : ℝ) < p.den := by exact_mod_cast h.1

theorem lower_pos : 0 < p.lower :=
  div_pos (by exact_mod_cast h.2.1) h.den_pos

theorem lower_le : p.lower ≤ p.upper :=
  div_le_div_of_nonneg_right (by exact_mod_cast h.2.2.1) h.den_pos.le

theorem upper_pos : 0 < p.upper := h.lower_pos.trans_le h.lower_le

theorem tests :
    StrictTests Section.radius rate p.lower p.upper p.right p.left p.bottom p.fstErr p.sndErr := by
  have hr : Section.radius = (radiusNum : ℝ) / nodeDen := by
    simp only [Section.radius, Section.coord, nodeDen, Int.cast_pow, Int.cast_ofNat]
  rw [hr]
  apply cancel h.den_pos
  · exact_mod_cast (show 0 < radiusNum by decide)
  · exact_mod_cast (show 0 < nodeDen by decide)
  · exact_mod_cast h.2.1
  · exact_mod_cast h.2.1.trans_le h.2.2.1
  · exact_mod_cast h.2.2.2.1
  · exact_mod_cast h.2.2.2.2.1
  · exact_mod_cast h.2.2.2.2.2.1
  · exact_mod_cast h.2.2.2.2.2.2

theorem error_nonneg : 0 ≤ p.fstErr ∧ 0 ≤ p.sndErr :=
  ⟨div_nonneg p.e.mag_nonneg h.den_pos.le, div_nonneg p.f.mag_nonneg h.den_pos.le⟩

set_option maxRecDepth 2048 in
theorem bounds :
    Mixed.Bounds Section.radius rate p.lower p.upper p.right p.left p.bottom p.sign := by
  refine ⟨Section.radius_pos, h.lower_pos, h.lower_le, p.a.abs_sgn,
    div_nonneg p.b.mag_nonneg h.den_pos.le, div_nonneg p.c.mag_nonneg h.den_pos.le,
    div_nonneg p.d.mag_nonneg h.den_pos.le, by norm_num [rate], by norm_num [rate], ?_, ?_⟩
  · apply lt_of_le_of_lt _ h.tests.extreme
    have he := div_nonneg h.error_nonneg.1 Section.radius_pos.le
    calc
      _ = (p.upper - p.lower + 1 + p.right) / p.upper := by
        rw [show p.upper - p.lower + 1 + p.right = p.upper - (p.lower - 1 - p.right) by ring,
          sub_div p.upper, div_self h.upper_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_right he) h.upper_pos.le
  · have hf := div_nonneg h.error_nonneg.2 Section.radius_pos.le
    linarith only [hf, h.tests.vertical]

set_option maxRecDepth 2048 in
theorem centre {e f : ℝ} (he : |e| ≤ p.fstErr) (hf : |f| ≤ p.sndErr) :
    Mixed.Centre Section.radius rate p.lower p.right p.left p.bottom e f := by
  constructor
  · refine lt_of_le_of_lt ?_ h.tests.original
    exact div_le_div_of_nonneg_right
      (add_le_add_left (add_le_add_left (div_le_div_of_nonneg_right he Section.radius_pos.le) _) _)
      h.lower_pos.le
  · refine lt_of_le_of_lt ?_ h.tests.vertical
    exact add_le_add_left (add_le_add_left
      (div_le_div_of_nonneg_right hf Section.radius_pos.le) _) _


theorem entries {a b c d : ℝ}
    (ha : p.a.Holds (a * p.den)) (hb : p.b.Holds (b * p.den))
    (hc : p.c.Holds (c * p.den)) (hd : p.d.Holds (d * p.den)) :
    Mixed.Entries p.lower p.upper p.right p.left p.bottom p.sign a b c d := by
  have hs := ha.scale p.a.sgn
  rw [← mul_assoc] at hs
  refine ⟨(div_le_iff₀ h.den_pos).mpr hs.1, (le_div_iff₀ h.den_pos).mpr hs.2, ?_, ?_, ?_⟩
  · exact (le_div_iff₀ h.den_pos).mpr (by
      simpa only [abs_mul, abs_of_pos h.den_pos] using hb.abs_le)
  · exact (le_div_iff₀ h.den_pos).mpr (by
      simpa only [abs_mul, abs_of_pos h.den_pos] using hc.abs_le)
  · exact (le_div_iff₀ h.den_pos).mpr (by
      simpa only [abs_mul, abs_of_pos h.den_pos] using hd.abs_le)

end Passed

/-- The derivative tests alone are unconditional consequences of the integer table. -/
theorem mixed_bounds {i j : Node} (h : Follows i j) :
    Mixed.Bounds Section.radius rate (onEdge i j).lower (onEdge i j).upper
      (onEdge i j).right (onEdge i j).left (onEdge i j).bottom (onEdge i j).sign :=
  (edge_valid h).bounds

end Kirchhoff.Certificate.Table
