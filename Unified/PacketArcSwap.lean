module

public import Unified.PacketArcRoot
public import Weights.ClusterPassive

@[expose] public section

/-!
# Replacing the active input while retaining the old packet errors

Only the marked active coordinates are changed. The weighted passive
contribution to the initial budget is exactly invariant, both on the
old support and after extension by zero.
-/

noncomputable section
namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open scoped Classical

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
  {A : Finset ι} {low : ι} {i : J} {e : J → ι} {z y : ι → Pair}
  {x : Modal.Mark.Chart J} {L κ : ι → ℝ} {H E E' : ℝ}

omit [Fintype ι] [Fintype J] [DecidableEq J] in
theorem SectionIndex.swap (b : SectionIndex A low i e)
    (y : ι → Pair) (x : Modal.Mark.Chart J) :
    ∃ z : ι → Pair, ChartAt low i e z x ∧ ∀ j ∉ A, z j = y j := by
  let k := fun (j : ι) (hj : j ∈ A) => (b.cover j hj).choose
  let z := fun j => if h : j ∈ A then if j = low then (0 : Pair) else x (k j h) else y j
  have hl := b.active i
  rw [b.marked] at hl
  refine ⟨z,⟨by simp only [z,dite_eq_left hl,ite_true],?_⟩,fun j hj => by simp [z,hj]⟩
  intro j hj
  have hn : e j ≠ low := by rw [← b.marked]; exact fun h => hj (b.injective h)
  have he : k (e j) (b.active j) = j := b.injective (b.cover _ (b.active j)).choose_spec
  simp [z,b.active j,hn,he]


omit [Fintype ι] in
theorem SectionIndex.section_bound (b : SectionIndex A low i e) (u : ChartAt low i e z x)
    (hβ : 0 ≤ H) (h : 0 ≤ Modal.Mark.margin H E 0 0 i x) {B : ℝ}
    (hE : E + 2 ≤ B) (hB : 0 ≤ B) (hp : ∀ j ∉ A, ‖z j‖ ≤ B) :
    ∀ j, ‖z j‖ ≤ B := by
  intro j
  by_cases hj : j ∈ A
  · obtain ⟨k,rfl⟩ := b.cover j hj
    by_cases hk : k = i
    · subst k
      rw [b.marked,u.zero,norm_zero]
      exact hB
    rw [u.read k hk,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    have hq := Gevrey.EventDiff.coord_bound hβ h k hk
    exact (max_le hq.1 hq.2).trans hE
  exact hp j hj

theorem initialBudget_same (hL : ∀ j ∈ A, L j = 1) (hp : ∀ j ∉ A, z j = y j)
    (κ : ι → ℝ) :
    initialBudget L κ z = initialBudget L κ y := by
  refine sum_congr rfl ?_
  intro j _
  by_cases hj : j ∈ A
  · simp [excess,hL j hj]
  rw [hp j hj]

theorem rootBudget_same (hp : ∀ j ∉ A, z j = y j)
    (H E E' : ℝ) (κ : ι → ℝ) :
    rootBudget H E E' κ A z = rootBudget H E E' κ A y := by
  have he : (∑ j ∈ Aᶜ, ‖z j‖^2) = ∑ j ∈ Aᶜ, ‖y j‖^2 :=
    sum_congr rfl fun j hj => by rw [hp j (mem_compl.mp hj)]
  rw [rootBudget,rootBudget,he]


variable {D : ι → Param} {r : ι → ℝ} {f : Packets D r}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β θ δ ε : ℝ}

omit [Fintype ι] in
theorem central_shift (h : central (assemble y f) = y) (z : ι → Pair) :
    central (assemble z f) = z := by
  funext j
  have h₀ := congrFun h j
  rw [central,assemble_apply] at h₀
  rw [central,assemble_apply]
  have hz : f j (centre D r j) = 0 := add_left_cancel (h₀.trans (add_zero _).symm)
  rw [hz,add_zero]

theorem SectionIndex.signed_swap (b : SectionIndex A low i e)
    (u : ChartAt low i e z x)
    (hθ : |θ| = 1) (hβ : 0 ≤ β) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (he : ε ≤ 1) (hs : (β+E+3)*ε ≤ δ^2/2)
    (hx : δ^2 ≤ Modal.Mark.margin β E 0 0 i x)
    (hz : ∀ j, ‖z j‖ ≤ H) (hf : f ∈ Candidate.Tube D r)
    (hc : rootBudget H E E' (fun j => tolerance (r j)) A z ≤ ε) :
    let y := restored ν low θ β E' z f
    energy ν β y f = E' ∧ δ/2 ≤ θ * ((y low).2 + meanV ν low f) := by
  have hh : θ^2 = 1 := by rw [← sq_abs,hθ,one_pow]
  obtain ⟨hX,hV,_⟩ := adjustments ν hz (h := f) (κ := fun j => tolerance (r j)) hf
    (fun j => tolerance_le_one _) hH A low E E'
  have hq := Gevrey.EventDiff.passive_small hβ hE ((sq_nonneg _).trans hx)
    (hX.trans hc) (hV.trans hc) he
  rw [b.margin u] at hq
  have hm : (δ/2)^2 ≤ E' - energy ν β (replaceV low z 0) f + (meanV ν low f)^2 := by
    linarith only [hx,hs,(abs_le.mp hq).1,sq_nonneg δ]
  refine ⟨sectionVelocity_energy ν _ _ _ hh ((sq_nonneg _).trans hm),?_⟩
  simp only [restored,replaceV,ite_true,sectionVelocity,lowRoot_shift hh]
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hm))

end Kirchhoff.Weights.Cluster
