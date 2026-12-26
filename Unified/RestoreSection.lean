module

public import Damping.ArcsLift

@[expose] public section

/-!
# The common signed energy root on a finite support

At a stopped arc the energy balance determines the square of the
omitted velocity. Its orientation then selects the sole possible
root, including at the terminal node where no outgoing arc exists.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore

open Damping.Arcs Set
open Finset (univ)

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {o : ι} {β E ε t : ℝ}
    {y : Modal.Mark.Chart ι} {x v : ι → ℝ → ℝ}

def available (A : Finset ι) (o : ι) (β E : ℝ) (y : Modal.Mark.Chart ι) : ℝ :=
  E - (∑ j ∈ A.erase o, (y j).2 ^ 2) - potential β (∑ j ∈ A.erase o, (y j).1 ^ 2)

def sectionPair (A : Finset ι) (o : ι) (ε β E : ℝ) (y : Modal.Mark.Chart ι)
    (i : ι) : ℝ × ℝ :=
  if i = o then (0, ε * Real.sqrt (available A o β E y)) else y i

theorem sectionPair_other {j : ι} (hj : j ≠ o) :
    sectionPair A o ε β E y j = y j := ite_eq_right hj

theorem available_eq (ho : o ∈ A) (hz : x o t = 0)
    (hr : ∀ j ∈ A, j ≠ o → (x j t, v j t) = y j) :
    available A o β E y = E - energy A β x v t + v o t ^ 2 := by
  have hx : (∑ j ∈ A.erase o, (y j).1 ^ 2) = ∑ j ∈ A.erase o, x j t ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    obtain ⟨hne,ha⟩ := Finset.mem_erase.mp hj
    rw [← hr j ha hne]
  have hv : (∑ j ∈ A.erase o, (y j).2 ^ 2) = ∑ j ∈ A.erase o, v j t ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    obtain ⟨hne,ha⟩ := Finset.mem_erase.mp hj
    rw [← hr j ha hne]
  rw [available, hx, hv, energy, mass, mass,
    ← Finset.sum_erase_add _ (fun j => v j t ^ 2) ho,
    ← Finset.sum_erase_add _ (fun j => x j t ^ 2) ho, hz, zero_pow (by decide : 2 ≠ 0),
    add_zero]
  ring

theorem sectionPair_energy (ho : o ∈ A) (hε : |ε| = 1) (hm : 0 ≤ available A o β E y)
    (hr : ∀ j ∈ A, (x j t, v j t) = sectionPair A o ε β E y j) :
    energy A β x v t = E := by
  have he := hr o ho
  rw [sectionPair, ite_eq_left rfl, Prod.mk.injEq] at he
  have hv : v o t ^ 2 = available A o β E y := by
    rw [he.2, mul_pow, Real.sq_sqrt hm, ← sq_abs ε, hε, one_pow, one_mul]
  have h := available_eq (β := β) (E := E) (y := y) ho he.1
    (fun j hj hn => (hr j hj).trans (sectionPair_other hn))
  linarith only [h,hv]

theorem sectionPair_unique (ho : o ∈ A) (hε : |ε| = 1)
    (he : energy A β x v t = E) (hz : x o t = 0) (hs : 0 ≤ ε * v o t)
    (hr : ∀ j ∈ A, j ≠ o → (x j t, v j t) = y j) :
    available A o β E y = v o t ^ 2 ∧
    ∀ j ∈ A, (x j t, v j t) = sectionPair A o ε β E y j := by
  have hm := available_eq (β := β) (E := E) ho hz hr
  rw [he, sub_self, zero_add] at hm
  refine ⟨hm,fun j hj => ?_⟩
  by_cases hn : j = o
  · subst j
    have hv : |v o t| = ε * v o t := by
      simpa only [abs_mul,hε,one_mul] using abs_of_nonneg hs
    have hε' : ε ^ 2 = 1 := by rw [← sq_abs, hε, one_pow]
    rw [sectionPair, ite_eq_left rfl, hz, hm, Real.sqrt_sq_eq_abs, hv, ← mul_assoc,
      ← sq, hε', one_mul]
  · exact (hr j hj hn).trans (sectionPair_other hn).symm

theorem margin_eq (A : Finset ι) (o : A) (β E : ℝ) (y : Modal.Mark.Chart ι) :
    Modal.Mark.margin β E 0 0 o (fun j => y j.val) = available A o.val β E y := by
  have hs (f : ι → ℝ) : (∑ j ∈ univ.erase o, f j.val) = ∑ j ∈ A.erase o.val, f j := by
    suffices h : (∑ j ∈ univ.erase o, f j.val) + f o.val =
        (∑ j ∈ A.erase o.val, f j) + f o.val from add_right_cancel h
    rw [Finset.sum_erase_add _ (fun j : A => f j.val) (Finset.mem_univ o),
      Finset.sum_erase_add _ f o.property, Finset.sum_coe_sort A f]
  unfold Modal.Mark.margin available potential
  dsimp only
  rw [hs (fun j => (y j).1 ^ 2), hs (fun j => (y j).2 ^ 2)]
  ring

theorem start_eq (A : Finset ι) (o : A) (ε β E : ℝ) (y : Modal.Mark.Chart ι) (i : A) :
    let z := Damping.Arcs.start o ε β E (fun j => y j.val)
    (z.1 i, z.2 i) = sectionPair A o.val ε β E y i.val := by
  intro z
  by_cases h : i = o
  · subst i
    obtain ⟨hx,hv⟩ := start_low o ε β E (fun j => y j.val)
    dsimp only [z]
    rw [hx,hv,sectionPair,ite_eq_left rfl,margin_eq]
  · exact (start_other ε β E (fun j : A => y j.val) h).trans
      (sectionPair_other (Subtype.val_injective.ne h)).symm

def spread (A : Finset ι) (x : A → ℝ → ℝ) (i : ι) : ℝ → ℝ :=
  if h : i ∈ A then x ⟨i,h⟩ else 0

@[simp] theorem spread_on (A : Finset ι) (x : A → ℝ → ℝ) (i : A) :
    spread A x i.val = x i := by simp [spread,i.property]

theorem mass_spread (A : Finset ι) (x : A → ℝ → ℝ) (t : ℝ) :
    mass A (spread A x) t = mass univ x t := by
  rw [mass, mass, ← Finset.sum_coe_sort A (fun i => spread A x i t ^ 2)]
  simp only [spread_on]

theorem spread_arc {ρ d : ι → ℝ} {X V : A → ℝ → ℝ} {J : Set ℝ}
    (h : IsArc univ β (fun j : A => ρ j.val) (fun j : A => d j.val) X V J) :
    IsArc A β ρ d (spread A X) (spread A V) J := by
  intro u hu i hi
  let j : A := ⟨i,hi⟩
  change HasDerivWithinAt (spread A X j.val) (ρ j.val * spread A V j.val u) J u ∧
    HasDerivWithinAt (spread A V j.val)
      (-ρ j.val * stiffness A β (spread A X) u * spread A X j.val u -
        2 * d j.val * spread A V j.val u) J u
  simp only [spread_on, stiffness, mass_spread]
  exact h u hu j (Finset.mem_univ _)

theorem sectionPair_arc (ho : o ∈ A) (hβ : 0 < β) {ρ d : ι → ℝ}
    (hd : ∀ i ∈ A, 0 ≤ d i) (hε : |ε| = 1) (hm : 0 ≤ available A o β E y) (T : ℝ) :
    ∃ x v : ι → ℝ → ℝ, IsArc A β ρ d x v (Icc 0 T) ∧
      (∀ j ∈ A, (x j 0,v j 0) = sectionPair A o ε β E y j) ∧ energy A β x v 0 = E := by
  let k : A := ⟨o,ho⟩
  have hm' : 0 ≤ Modal.Mark.margin β E 0 0 k (fun j => y j.val) := by
    rw [margin_eq]
    exact hm
  obtain ⟨X,V,hz,he,ha,_⟩ := start_arc (ρ := fun j : A => ρ j.val)
    (d := fun j : A => d j.val) hβ (fun j => hd _ j.property) hε hm' T
  refine ⟨spread A X, spread A V, spread_arc ha, ?_, ?_⟩
  · intro j hj
    let l : A := ⟨j,hj⟩
    change (spread A X l.val 0, spread A V l.val 0) = _
    rw [spread_on,spread_on,(hz l).1,(hz l).2]
    exact start_eq A k ε β E y l
  · rw [energy, mass_spread, mass_spread]
    exact he

end Kirchhoff.Unified.Stage.Restore
