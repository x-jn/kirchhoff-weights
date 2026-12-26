module

public import Kirchhoff.Certificate.TableChecks
public import Kirchhoff.Certificate.TablePrimary
public import Kirchhoff.Certificate.TableReference

@[expose] public section

/-!
# Independent enclosure comparisons

The first table reports the negated section image and derivative in
physical input coordinates. Undo that sign and compose its derivative
with each input frame. The second table already uses those columns.

These comparisons concern reported intervals. They are independent of
the argument establishing enclosure of the true solution.
-/

namespace Kirchhoff.Certificate.Table

open Itinerary

def entry (x : Output) (k : Fin 10) : I :=
  match k.val with
  | 0 => x.y
  | 1 => x.v
  | 2 => x.yu
  | 3 => x.vu
  | 4 => x.ys
  | 5 => x.vs
  | 6 => x.Cf
  | 7 => x.Df
  | 8 => x.Cg
  | _ => x.Dg

def commonDen : ℤ := nodeDen * frameDen

/-- First table in the basis of the second, with denominator `commonDen`. -/
def physical (i : Node) : Output :=
  let p := Primary.output i
  let r := input i
  ⟨p.y.scale (-frameDen), p.v.scale (-frameDen),
   (p.yu.scale (-r.a)).add (p.ys.scale (-r.c)),
   (p.vu.scale (-r.a)).add (p.vs.scale (-r.c)),
   (p.yu.scale (-r.b)).add (p.ys.scale (-r.d)),
   (p.vu.scale (-r.b)).add (p.vs.scale (-r.d)),
   p.Cf.scale frameDen, p.Df.scale frameDen, p.Cg.scale frameDen, p.Dg.scale frameDen⟩

/-- Common numerator interval over `unit * commonDen`. -/
def intersection (s t : I) : I :=
  ⟨max (s.lo * unit) (t.lo * commonDen), min (s.hi * unit) (t.hi * commonDen)⟩

def Overlap (s t : I) : Prop := (intersection s t).lo ≤ (intersection s t).hi

instance (s t : I) : Decidable (Overlap s t) := by unfold Overlap; infer_instance

def I.hull (s t : I) : I := ⟨min s.lo t.lo, max s.hi t.hi⟩

def I.product (s t : I) : I := (s.scale t.lo).hull (s.scale t.hi)

/-- Determinant numerators over the square of the ambient denominator. -/
def determinant (x : Output) : I :=
  (x.yu.product x.vs).add ((x.vu.product x.ys).scale (-1))

def I.hasInt (t : I) (z : ℤ) : Prop := t.lo ≤ z ∧ z ≤ t.hi

instance (t : I) (z : ℤ) : Decidable (t.hasInt z) := by unfold I.hasInt; infer_instance

/-- The first determinant encloses one. The second encloses the determinant
of the input frame, hence one after undoing that frame. -/
def Determinants (i : Node) : Prop :=
  (determinant (Primary.output i)).hasInt (nodeDen ^ 2) ∧
  ((determinant (Reference.output i)).scale (frameDen ^ 2)).hasInt (unit ^ 2 * (input i).det)

instance (i : Node) : Decidable (Determinants i) := by unfold Determinants; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem all_overlaps : ∀ (i : Node) (k : Fin 10),
    Overlap (entry (physical i) k) (entry (Reference.output i) k) := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem all_determinants : ∀ i : Node, Determinants i := by decide +kernel

theorem reference_ordered : ∀ i : Node, Ordered (Reference.output i) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- Componentwise comparison of the two meshes. The proof of inclusion of
the true orbit uses integration on the chosen grid for each node. -/
theorem reference_subset : ∀ (i : Node) (k : Fin 10),
    (entry (output i) k).lo ≤ (entry (Reference.output i) k).lo ∧
    (entry (Reference.output i) k).hi ≤ (entry (output i) k).hi := by
  decide +kernel

theorem primary_ordered : ∀ i : Node, Ordered (Primary.output i) := by decide +kernel

theorem commonDen_pos : (0 : ℝ) < commonDen := by
  exact_mod_cast (show 0 < commonDen by decide)

private theorem in_interval {q k z : ℤ} {t : I}
    (hq : (0 : ℝ) < q) (hk : (0 : ℝ) < k)
    (hl : t.lo * q ≤ z) (hh : z ≤ t.hi * q) :
    t.Holds ((z / ((q : ℝ) * k)) * k) := by
  rw [← div_div, div_mul_cancel₀ _ hk.ne']
  exact ⟨(le_div_iff₀ hq).mpr (by exact_mod_cast hl),
    (div_le_iff₀ hq).mpr (by exact_mod_cast hh)⟩

/-- Each of the 910 pairs has an actual common point, after scaling. -/
theorem common_point (i : Node) (k : Fin 10) :
    ∃ x : ℝ, (entry (physical i) k).Holds (x * commonDen) ∧ (entry (Reference.output i) k).Mem x := by
  let s := entry (physical i) k
  let t := entry (Reference.output i) k
  let z := (intersection s t).lo
  have hl : s.lo * unit ≤ z ∧ t.lo * commonDen ≤ z := ⟨le_max_left _ _, le_max_right _ _⟩
  have hh : z ≤ s.hi * unit ∧ z ≤ t.hi * commonDen := le_min_iff.mp (all_overlaps i k)
  refine ⟨z / ((unit : ℝ) * commonDen), in_interval unit_pos_real commonDen_pos hl.1 hh.1, ?_⟩
  rw [mul_comm (unit : ℝ)]
  exact in_interval commonDen_pos unit_pos_real hl.2 hh.2

theorem I.hasInt.real {s : I} {z : ℤ} (hz : s.hasInt z) : s.Holds (z : ℝ) :=
  ⟨by exact_mod_cast hz.1, by exact_mod_cast hz.2⟩

/-- Both determinant intervals contain the expected value in their own
basis. The second value is the determinant of the actual source frame. -/
theorem determinant_values (i : Node) :
    (determinant (Primary.output i)).Holds (1 * (nodeDen : ℝ) ^ 2) ∧
    (determinant (Reference.output i)).Holds
      (((input i).det : ℝ) / (frameDen : ℝ) ^ 2 * (unit : ℝ) ^ 2) := by
  obtain ⟨h₁, h₂⟩ := all_determinants i
  have hf : (0 : ℝ) < (frameDen : ℝ) ^ 2 := by
    exact_mod_cast (show 0 < frameDen ^ 2 by decide)
  constructor
  · simpa only [Int.cast_pow, one_mul] using h₁.real
  · let t := determinant (Reference.output i)
    change ((t.scale (frameDen ^ 2)).hasInt (unit ^ 2 * (input i).det)) at h₂
    have hb := h₂.real
    simp only [I.scale, ite_eq_right (not_lt.mpr (sq_nonneg frameDen)), I.Holds,
      Int.cast_mul, Int.cast_pow] at hb
    rw [div_mul_eq_mul_div, mul_comm ((input i).det : ℝ)]
    refine ⟨(le_div_iff₀ hf).mpr ?_, (div_le_iff₀ hf).mpr ?_⟩
    · rw [mul_comm]
      exact hb.1
    · exact hb.2.trans (mul_comm _ _).le

/-- The hull of the four endpoint products encloses the product of
arbitrary represented values, with no sign assumptions. -/
theorem I.Holds.product {s t : I} {x y : ℝ} (hx : s.Holds x) (hy : t.Holds y) :
    (s.product t).Holds (x * y) := by
  have hl := hx.scale t.lo
  have hh := hx.scale t.hi
  have hlo₁ : ((s.scale t.lo).lo : ℝ) ≤ t.lo * x := hl.1
  have hhi₁ : (t.lo : ℝ) * x ≤ (s.scale t.lo).hi := hl.2
  have hlo₂ : ((s.scale t.hi).lo : ℝ) ≤ t.hi * x := hh.1
  have hhi₂ : (t.hi : ℝ) * x ≤ (s.scale t.hi).hi := hh.2
  rw [mul_comm]
  simp only [I.product, I.hull, Holds, Int.cast_min, Int.cast_max]
  rcases le_total 0 x with h | h
  · exact ⟨min_le_of_left_le (hlo₁.trans (mul_le_mul_of_nonneg_right hy.1 h)),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right hy.2 h).trans hhi₂)⟩
  · exact ⟨min_le_of_right_le (hlo₂.trans (mul_le_mul_of_nonpos_right hy.2 h)),
      le_max_of_le_left ((mul_le_mul_of_nonpos_right hy.1 h).trans hhi₁)⟩

theorem determinant_holds {x : Output} {q a b c d : ℝ}
    (ha : x.yu.Holds (a * q)) (hb : x.ys.Holds (b * q))
    (hc : x.vu.Holds (c * q)) (hd : x.vs.Holds (d * q)) :
    (determinant x).Holds ((a * d - b * c) * q ^ 2) := by
  have h := (ha.product hd).add ((hc.product hb).scale (-1))
  have he : (a * d - b * c) * q ^ 2 =
      a * q * (d * q) + ((-1 : ℤ) : ℝ) * (c * q * (b * q)) := by
    push_cast
    ring
  rw [he]
  exact h

end Kirchhoff.Certificate.Table
