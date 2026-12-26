module

public import Kirchhoff.Certificate.TableMixed
public import Kirchhoff.Certificate.TableRatios
public import Kirchhoff.Certificate.EventDiff

@[expose] public section

/-!
# Postprocessing of a physical return enclosure

`RawBounds` states what a proof of the integration must supply about the
unsigned map in source-frame coordinates. The centre and derivative may
come from independent enclosures. We apply the two sign changes, translate
by the receiving centre and project both columns through the inverse frame.
All inequalities for the resulting mixed update are then consequences of
`edge_valid`, which was checked on all 93 edges.
-/

noncomputable section

namespace Kirchhoff.Certificate.Table

open Itinerary

/-- A raw, unsigned return with the source-frame change already applied. -/
structure RawBounds (i : Node) (f : ℝ × ℝ → ℝ × ℝ) : Prop where
  centre : (output i).y.Mem (f 0).1 ∧ (output i).v.Mem (f 0).2
  deriv : ∀ z, ‖z‖ ≤ Section.radius → DifferentiableAt ℝ f z ∧
    (output i).yu.Mem (fderiv ℝ f z (1,0)).1 ∧
    (output i).vu.Mem (fderiv ℝ f z (1,0)).2 ∧
    (output i).ys.Mem (fderiv ℝ f z (0,1)).1 ∧
    (output i).vs.Mem (fderiv ℝ f z (0,1)).2

/-- The signed return in the receiving frame. -/
def G (i j : Node) (f : ℝ × ℝ → ℝ × ℝ) : ℝ × ℝ → ℝ × ℝ :=
  Event.projected (input j) (Section.center j) (Event.highSign i.val • f)

theorem exitSign_eq (i : Node) : (exitSign i : ℝ) = Event.highSign i.val := by
  by_cases h : i.val = 90
  · simp [exitSign, h]
  · have hv : i.val < 90 := by omega
    simp [exitSign, hv, Event.highSign_before hv]

theorem signed_mem (i : Node) {s : I} {x : ℝ} (hx : s.Mem x) :
    (s.scale (exitSign i)).Mem (Event.highSign i.val * x) := by
  unfold I.Mem at *
  rw [mul_assoc, ← exitSign_eq]
  exact hx.scale _

theorem delta_mem (i : Node) (v : ℤ) {s : I} {x : ℝ} (hx : s.Mem x) :
    (delta i s v).Mem (Event.highSign i.val * x - Section.coord v) := by
  have h := I.Holds.add (signed_mem i hx) (I.holds_point (-(v * 2 ^ 26)))
  unfold I.Mem delta
  rw [sub_mul, sub_eq_add_neg]
  have he : -(Section.coord v * (unit : ℝ)) = ((-(v * 2 ^ 26) : ℤ) : ℝ) := by
    simp only [Section.coord, unit, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  rw [he]
  exact h

/-- The integer interval projection encloses the actual linear change
of frame. The determinant is that of the integer matrix. -/
theorem project_mem {r : Input} {s t : I} {z : ℝ × ℝ} (hr : 0 < r.det)
    (hs : s.Mem z.1) (ht : t.Mem z.2) :
    (project r s t).1.Holds ((Event.project r z).1 * ((unit * r.det : ℤ) : ℝ)) ∧
    (project r s t).2.Holds ((Event.project r z).2 * ((unit * r.det : ℤ) : ℝ)) := by
  have hd : (0 : ℝ) < r.det := by exact_mod_cast hr
  unfold I.Mem at hs ht
  rw [Event.project_apply]
  constructor
  · have h := (hs.scale (frameDen * r.d)).add (ht.scale (-(frameDen * r.b)))
    convert h using 1
    · rfl
    simp only [Int.cast_neg, Int.cast_mul]
    field_simp
    ring
  · have h := (hs.scale (-(frameDen * r.c))).add (ht.scale (frameDen * r.a))
    convert h using 1
    · rfl
    simp only [Int.cast_neg, Int.cast_mul]
    field_simp
    ring

theorem I.Holds.scaled {s : I} {x : ℝ} {k : ℤ} (h : s.Holds (x * k)) (hk : (0 : ℝ) < k) :
    |x| ≤ (s.mag : ℝ) / k := by
  apply (le_div_iff₀ hk).mpr
  simpa only [abs_mul, abs_of_pos hk] using h.abs_le

variable {i j : Node} {f : ℝ × ℝ → ℝ × ℝ}

theorem mixed_centre (h : Follows i j) (hf : RawBounds i f) :
    Mixed.Centre Section.radius rate (onEdge i j).lower
      (onEdge i j).right (onEdge i j).left (onEdge i j).bottom
      (G i j f 0).1 (G i j f 0).2 := by
  have hproject := project_mem (z := Event.highSign i.val • f 0 - Section.center j)
    (Section.det_pos j)
    (delta_mem i (input j).y hf.centre.1)
    (delta_mem i (input j).v hf.centre.2)
  have hp := edge_valid h
  exact hp.centre (hproject.1.scaled hp.den_pos) (hproject.2.scaled hp.den_pos)

theorem mixed_encloses (h : Follows i j) (hf : RawBounds i f) :
    Mixed.Encloses Section.radius (onEdge i j).lower (onEdge i j).upper
      (onEdge i j).right (onEdge i j).left (onEdge i j).bottom (onEdge i j).sign
      (G i j f) := by
  intro z hz
  obtain ⟨hd, hyu, hvu, hys, hvs⟩ := hf.deriv z hz
  have hs : DifferentiableAt ℝ (Event.highSign i.val • f) z :=
    hd.const_smul (Event.highSign i.val)
  have hg : DifferentiableAt ℝ (G i j f) z :=
    (Event.project (input j)).differentiableAt.comp z (hs.sub_const (Section.center j))
  have hcol (w : ℝ × ℝ) : fderiv ℝ (G i j f) z w =
      Event.project (input j) (Event.highSign i.val • fderiv ℝ f z w) := by
    rw [G, Event.fderiv_projected _ _ hs, fderiv_const_smul hd]
    rfl
  have hu := project_mem (z := Event.highSign i.val • fderiv ℝ f z (1,0))
    (Section.det_pos j) (signed_mem i hyu) (signed_mem i hvu)
  have hv := project_mem (z := Event.highSign i.val • fderiv ℝ f z (0,1))
    (Section.det_pos j) (signed_mem i hys) (signed_mem i hvs)
  refine ⟨_, hg.hasFDerivAt, ?_⟩
  rw [hcol, hcol]
  exact (edge_valid h).entries hu.1 hv.1 hu.2 hv.2

end Kirchhoff.Certificate.Table
