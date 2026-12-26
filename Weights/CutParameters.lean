module

public import Weights.CutMovingEnds

@[expose] public section

/-!
# Joint variables for the four physical cuts

A frequency tuple has four independent entries. Its restriction to an
edge uses precisely that edge's active modes. At a shared mark the
normalized settings, including the two scalar parameters, are identical.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference

open Filter Set Modal Modal.Mark Cascade Cascade.MarkTemplates Cascade.Factors CutAssembly
open scoped ContDiff Topology

def rates (a f g : ℝ) (r : Fin 4) (z : Profile.Quad) : Rates r :=
  active (Profile.template a f g r z)

abbrev nominalRates (a f g : ℝ) (r : Fin 4) : Rates r :=
  rates a f g r (fun _ => 1)

theorem smooth_rates (a f g : ℝ) (r : Fin 4) :
    ContDiff ℝ ∞ (rates a f g r) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases r <;> fin_cases i
  all_goals first
    | change ContDiff ℝ ∞ (fun z : Profile.Quad => f * z 0)
    | change ContDiff ℝ ∞ (fun z : Profile.Quad => g * z 1)
    | change ContDiff ℝ ∞ (fun z : Profile.Quad => a * f * z 2)
    | change ContDiff ℝ ∞ (fun z : Profile.Quad => a * g * z 3)
  all_goals fun_prop

theorem edge_rates (a f g : ℝ) (r : Fin 4) (z : Profile.Quad) :
    Cut.edge r (pair r) (rates a f g r z) = Profile.template a f g r z := by
  let e := Profile.template a f g r z
  have ha := Cut.edge_active (pair := pair r) (placement r) (placement_inclusion r)
    (e := e) (a := a) (f := f) (g := g) ⟨z,rfl⟩
  rw [show activeFreq (placement r) e = active e from placement_active e] at ha
  exact ha

theorem anchor_rates (a f g : ℝ) (r : Fin 4) (d : Bool) (z : Profile.Quad) :
    anchor a r (pair r) d (rates a f g r z) = key a d (Profile.template a f g r z) := by
  rw [anchor,edge_rates]

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ}

theorem anchor_key (ha : 0 < a) (f g : ℝ) (r : Fin 4) (d : Bool) :
    anchor a r (pair r) d (nominalRates a f g r) =
      key a false (Profile.nominal a f g (phase d r)) := by
  rw [nominalRates,anchor_rates]
  cases d
  · fin_cases r <;> rfl
  · exact key_nominal ha f g r

theorem anchor_mem (ha : 0 < a) (hV : ∀ r, V ∈ 𝓝 (key a false (Profile.nominal a f g r)))
    (r : Fin 4) (d : Bool) :
    anchor a r (pair r) d (nominalRates a f g r) ∈ V := by
  rw [anchor_key ha]
  exact mem_of_mem_nhds (hV _)

/-- A pair of consecutive factors feeds the same mark across a join.
The last edge changes the clock once to match the following generation. -/
theorem key_join (ha : 0 < a) (f g : ℝ) (r : Fin 4) (z z' : Profile.Quad)
    (hz : r ≠ 3 → z' = z) (hn : r = 3 → z' 0 = z 2 ∧ z' 1 = z 3) :
    key a true (Profile.template a f g r z) =
      key a false (Profile.template a f g (phase true r) z') := by
  by_cases h : r = 3
  · obtain ⟨he,he'⟩ := hn h
    subst r
    rw [show phase true 3 = 0 by decide]
    apply Prod.ext
    · exact show phase true 3 = phase false 0 by decide
    funext i
    fin_cases i <;> simp [key, endpoint, Profile.template,show offset true 3 = 1 by decide,
      show offset false 0 = 0 by decide,he,he',mul_assoc,inv_mul_cancel_left₀ ha.ne']
  · rw [hz h]
    fin_cases r <;> first | rfl | contradiction

/-- Both sides evaluate precisely the same smooth state and period in
the clock of the supported pair. The two independent sign choices and
the physical clock factors are applied only after this identification. -/
theorem normalized_join (ha : 0 < a) (f g : ℝ) (r : Fin 4) (z z' : Profile.Quad)
    (hz : r ≠ 3 → z' = z) (hn : r = 3 → z' 0 = z 2 ∧ z' 1 = z 3)
    (q : ℝ × ℝ) :
    let s := phase true r
    normalized a r (pair r) true (q,rates a f g r z) =
      normalized a s (pair s) false (q,rates a f g s z') := by
  dsimp only [normalized]
  rw [anchor_rates,anchor_rates,key_join ha f g r z z' hz hn]

theorem chart_join (m : MovingMarks β E B V y T) (ha : 0 < a) (f g : ℝ)
    (r : Fin 4) (z z' : Profile.Quad)
    (hz : r ≠ 3 → z' = z) (hn : r = 3 → z' 0 = z 2 ∧ z' 1 = z 3)
    (q : ℝ × ℝ) :
    let s := phase true r
    let k := anchor a r (pair r) true (nominalRates a f g r)
    let k' := anchor a s (pair s) false (nominalRates a f g s)
    let p := normalized a r (pair r) true (q,rates a f g r z)
    let p' := normalized a s (pair s) false (q,rates a f g s z')
    m.state k p = m.state k' p' ∧ m.period k p = m.period k' p' := by
  dsimp only
  have he : anchor a r (pair r) true (nominalRates a f g r) =
      anchor a (phase true r) (pair (phase true r)) false (nominalRates a f g (phase true r)) :=
    (anchor_key ha f g r true).trans (anchor_rates a f g _ _ _).symm
  rw [he, normalized_join ha f g r z z' hz hn]
  exact ⟨rfl,rfl⟩

end Kirchhoff.Weights.CutReference
