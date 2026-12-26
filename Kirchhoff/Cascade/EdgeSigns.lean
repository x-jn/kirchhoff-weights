module

public import Kirchhoff.Cascade.EdgeTypes
public import Kirchhoff.Cascade.CutAssembly

@[expose] public section

/-!
# Choosing the two lifts of each active template

An edge is reflected only on its source G oscillator. The two possible
lifts are indexed independently of the phase residue. Their actual order
is fixed by matching the marked states on the infinite itinerary.
-/

noncomputable section

namespace Kirchhoff.Cascade.EdgeTypes

open Modal Modal.Mark Factors MarkTemplates

abbrev Signs := Fin 4 → Bool → Fin 2 → ℝ

def convention (v : Signs) : SignLifts.Convention := fun m => v (Fin.ofNat 4 m)

def reflection (s : Bool) : Fin 3 → ℝ := if s then ![1,-1,1] else ![1,1,1]

theorem reflection_unit (s : Bool) (j : Fin 3) : reflection s j ^ 2 = 1 := by
  cases s <;> fin_cases j <;> simp [reflection]

theorem reflection_first (s : Bool) (d : Bool) (u : Fin 4) :
    reflection s (embedPair d u 0) = 1 := by
  cases s <;> cases d <;> fin_cases u <;> rfl

def tags (v : Signs) (m : ℕ) : Bool :=
  decide (SignLifts.edge (convention v) m = ![1,-1,1])

variable {p N : ℕ} {v : Signs}

/-- Restriction of the selected reflection to the true active union. -/
def edgeSign (k : K p Bool) : Axis k → ℝ := reflection k.2 ∘ placement (phase k)

theorem edgeSign_unit (k : K p Bool) (j : Axis k) : edgeSign k j ^ 2 = 1 :=
  reflection_unit _ _

theorem edgeSign_first (k : K p Bool) (d : Bool) : edgeSign k (pair k d 0) = 1 := by
  rw [edgeSign, Function.comp_apply, pair, placement_inclusion, reflection_first]

/-- The lifted endpoint signs of a single finite type. -/
def markSign (v : Signs) (k : K p Bool) (d : Bool) : Fin 2 → ℝ :=
  (edgeSign k ∘ pair k d) * v (phase k) d

theorem markSign_unit (hv : ∀ u d i, v u d i ^ 2 = 1)
    (k : K p Bool) (d : Bool) (j : Fin 2) : markSign v k d j ^ 2 = 1 := by
  simp only [markSign, Pi.mul_apply, Function.comp_apply, mul_pow, edgeSign_unit, hv, one_mul]

theorem markSign_first (hf : ∀ u d, v u d 0 = 1)
    (k : K p Bool) (d : Bool) : markSign v k d 0 = 1 := by
  simp only [markSign, Pi.mul_apply, Function.comp_apply, edgeSign_first, hf, one_mul]

theorem reflection_tags (hv : ∀ u d i, v u d i ^ 2 = 1) (hf : ∀ u d, v u d 0 = 1)
    (m : ℕ) : reflection (tags v m) = SignLifts.edge (convention v) m := by
  by_cases h : SignLifts.edge (convention v) m = ![1,-1,1]
  · rw [tags, decide_eq_true h, h]
    rfl
  rw [tags, decide_eq_false h]
  exact ((SignLifts.finite_edges (v := convention v)
    (fun _ _ _ => hv _ _ _) (fun _ _ => hf _ _) m).resolve_right h).symm

theorem markSign_index (p : ℕ) [NeZero p] (hv : ∀ u d i, v u d i ^ 2 = 1)
    (hf : ∀ u d, v u d 0 = 1) (m : ℕ) (d : Bool) :
    markSign v (atIndex p (tags v) m) d = SignLifts.mark (convention v) (m + d.toNat) := by
  rw [← SignLifts.match_sign (v := convention v) (fun _ _ _ => hv _ _ _) m d]
  funext i
  simp only [markSign, Pi.mul_apply, Function.comp_apply, edgeSign, pair, placement_inclusion,
    phase_index]
  rw [show (atIndex p (tags v) m).2 = tags v m by rfl, reflection_tags hv hf]
  rfl

theorem markSign_adjacent (p : ℕ) [NeZero p] (hv : ∀ u d i, v u d i ^ 2 = 1)
    (hf : ∀ u d, v u d 0 = 1) (m : ℕ) :
    markSign v (atIndex p (tags v) m) true = markSign v (atIndex p (tags v) (m+1)) false := by
  rw [markSign_index p hv hf, markSign_index p hv hf]
  rfl

section System

variable {a f g β E : ℝ} {y : Key → Pair} {T : Key → ℝ}
    (P : CutAssembly.System a f g β E y T)

def signs : Signs := fun u => (P u).v

theorem signs_unit (u : Fin 4) (d : Bool) (i : Fin 2) : signs P u d i ^ 2 = 1 :=
  (P u).signs d i

end System

end Kirchhoff.Cascade.EdgeTypes
