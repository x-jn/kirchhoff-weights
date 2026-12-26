module

public import Damping.ArcsProfile
public import Damping.ArcsExistence
public import Kirchhoff.Gevrey.EventDiffLift

@[expose] public section

/-!
# Signed section lift with the energy as a coordinate

A change of total energy is absorbed into the constant kinetic offset.
The signed low velocity is restored only after computing the available
squared velocity. This permits the use of both orientations and of
the same chart at an interior middle.
-/

noncomputable section

namespace Damping.Arcs

open Set Finset Kirchhoff
open Kirchhoff.Gevrey.EventDiff
open Kirchhoff.Cascade.ShortArcs (restrict ideal_energy coords_le state_le)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def orient (i : ι) (σ : ℝ) (z : Modal.State ι) : Modal.State ι :=
  (z.1, fun j => if j = i then σ * z.2 j else z.2 j)

def start (i : ι) (σ β E : ℝ) (y : Modal.Mark.Chart ι) : Modal.State ι :=
  orient i σ (Modal.Mark.restore β E 0 0 i y)

def sectionLift (i : ι) (σ β E X V : ℝ) (y : Modal.Mark.Chart ι) : Modal.State ι :=
  orient i σ (lift β E i y X V)

variable {β E E' X V Y W m σ ε D : ℝ} {i : ι} {x y : Modal.Mark.Chart ι}

omit [Fintype ι] in
theorem orient_sub (i : ι) (σ : ℝ) (z w : Modal.State ι) :
    orient i σ z - orient i σ w = orient i σ (z-w) := by
  apply Prod.ext
  · rfl
  · funext j
    by_cases h : j = i <;> simp [orient, h, mul_sub]

theorem orient_norm (hσ : |σ| = 1) (i : ι) (z : Modal.State ι) :
    ‖orient i σ z‖ ≤ ‖z‖ := by
  apply state_le (norm_nonneg _)
  intro j
  refine ⟨(coords_le z j).1, ?_⟩
  by_cases h : j = i <;> simpa [orient, h, abs_mul, hσ] using (coords_le z j).2

theorem start_low (i : ι) (σ β E : ℝ) (y : Modal.Mark.Chart ι) :
    (start i σ β E y).1 i = 0 ∧
    (start i σ β E y).2 i = σ * Real.sqrt (Modal.Mark.margin β E 0 0 i y) := by
  simp [start, orient, Modal.Mark.restore]

theorem start_other (σ β E : ℝ) (y : Modal.Mark.Chart ι) {j : ι} (hj : j ≠ i) :
    ((start i σ β E y).1 j, (start i σ β E y).2 j) = y j := by
  simp [start, orient, Modal.Mark.restore, hj]

theorem start_energy (hσ : |σ| = 1) (hm : 0 ≤ Modal.Mark.margin β E 0 0 i y) :
    Modal.energy β (start i σ β E y) = E := by
  have hs : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  refine Eq.trans ?_ (ideal_energy hm)
  unfold Modal.energy
  have hv : (∑ j, (start i σ β E y).2 j ^ 2) =
      ∑ j, (Modal.Mark.restore β E 0 0 i y).2 j ^ 2 := by
    refine sum_congr rfl ?_
    intro j _
    by_cases h : j = i <;> simp [start, orient, h, mul_pow, hs]
  rw [hv]
  rfl

theorem sectionLift_parameter (i : ι) (σ β E X V : ℝ) (y : Modal.Mark.Chart ι) :
    sectionLift i σ β E X V y =
      start i σ (β+X) (E-V-potential β X) y := by
  have he : Modal.Mark.margin β E (-X) (-V) i y =
      Modal.Mark.margin (β + X) (E - V - potential β X) 0 0 i y := by
    unfold Modal.Mark.margin potential
    dsimp only
    ring
  simp only [sectionLift, lift, start, Modal.Mark.restore, he]

theorem sectionLift_offset (i : ι) (σ β E E' X V : ℝ) (y : Modal.Mark.Chart ι) :
    sectionLift i σ β E' X V y =
      sectionLift i σ β E X (V + (E-E')) y := by
  rw [sectionLift_parameter, sectionLift_parameter]
  rw [show E - (V + (E-E')) = E' - V by ring]

theorem restrict_start (A : Finset ι) (i : A) (σ β E : ℝ) (y : Modal.Mark.Chart ι) :
    restrict A (start i.val σ β E y) =
      sectionLift i σ β E (∑ j ∈ Aᶜ, (y j).1 ^ 2) (∑ j ∈ Aᶜ, (y j).2 ^ 2)
        (fun j => y j.val) := by
  rw [sectionLift, ← restrict_restore]
  apply Prod.ext
  · rfl
  · funext j
    simp only [start, orient, Kirchhoff.Cascade.ShortArcs.restrict, Subtype.val_inj]

theorem start_ideal (A : Finset ι) (i : A) (σ β E : ℝ) (y : Modal.Mark.Chart ι) :
    restrict A (start i.val σ β E y) =
      start i σ (β + ∑ j ∈ Aᶜ, (y j).1 ^ 2)
        (E - (∑ j ∈ Aᶜ, (y j).2 ^ 2) - potential β (∑ j ∈ Aᶜ, (y j).1 ^ 2))
        (fun j => y j.val) := by
  rw [restrict_start, sectionLift_parameter]


theorem sectionLift_small (hσ : |σ| = 1) (hβ : 0 ≤ β) (hE : 0 ≤ E)
    (hm : 0 < m) (he : ε ≤ 1) (hsmall : (β+E+3)*ε ≤ m^2/2)
    (hx : m^2 ≤ Modal.Mark.margin β E 0 0 i x)
    (hX : |X| ≤ ε) (hV : |V + (E-E')| ≤ ε) :
    ‖sectionLift i σ β E' X V x - start i σ β E x‖ ≤ (β+E+3) / m * ε := by
  rw [sectionLift_offset i σ β E E', sectionLift, start, orient_sub]
  exact (orient_norm hσ _ _).trans (lift_small hβ hE hm he hsmall hx hX hV)

/-- At fixed passive pairs and total energy, the error in a section
difference gains the distance between its two arguments. -/
theorem sectionLift_mixed (hn : Fintype.card ι ≤ 3) (hσ : |σ| = 1)
    (hβ : 0 ≤ β) (hE : 0 ≤ E) (hm : 0 < m) (hD : 0 ≤ D)
    (he : ε ≤ 1) (hsmall : (β+E+3)*ε ≤ m^2/2)
    (hx : m^2 ≤ Modal.Mark.margin β E 0 0 i x) (hy : m^2 ≤ Modal.Mark.margin β E 0 0 i y)
    (hd : ∀ j, j ≠ i → ‖x j - y j‖ ≤ D)
    (hX : |X| ≤ ε) (hV : |V + (E-E')| ≤ ε) :
    ‖sectionLift i σ β E' X V x - sectionLift i σ β E' X V y‖ ≤ liftFactor β E m * D ∧
    ‖(sectionLift i σ β E' X V x - sectionLift i σ β E' X V y) -
      (start i σ β E x - start i σ β E y)‖ ≤ liftError β E m * ε * D ∧
    ‖start i σ β E x - start i σ β E y‖ ≤ liftFactor β E m * D := by
  have hz := mul_nonneg ((abs_nonneg _).trans hX) hD
  obtain ⟨h₁, h₂, h₃⟩ := lift_diff hn hβ hE hm hD he hsmall hx hy hd hX hV hX hV
    (by simpa only [sub_self, abs_zero] using hz) (by simpa only [sub_self, abs_zero] using hz)
  rw [sectionLift_offset i σ β E E' X V x, sectionLift_offset i σ β E E' X V y]
  simp only [sectionLift, start, orient_sub]
  exact ⟨(orient_norm hσ _ _).trans h₁, (orient_norm hσ _ _).trans h₂,
    (orient_norm hσ _ _).trans h₃⟩

/-- A prescribed full energy and the coordinates other than the low
pair determine a solution on any common window. -/
theorem start_arc {ρ d : ι → ℝ} (hβ : 0 < β) (hd : ∀ j, 0 ≤ d j)
    (hσ : |σ| = 1) (hm : 0 ≤ Modal.Mark.margin β E 0 0 i y) (T : ℝ) :
    ∃ x v : ι → ℝ → ℝ,
      (∀ j, x j 0 = (start i σ β E y).1 j ∧ v j 0 = (start i σ β E y).2 j) ∧
      energy univ β x v 0 = E ∧ IsArc univ β ρ d x v (Icc 0 T) ∧
      ∀ X V : ι → ℝ → ℝ,
        (∀ j, X j 0 = (start i σ β E y).1 j ∧ V j 0 = (start i σ β E y).2 j) →
        IsArc univ β ρ d X V (Icc 0 T) →
        ∀ t ∈ Icc 0 T, ∀ j, x j t = X j t ∧ v j t = V j t := by
  obtain ⟨x, v, hz, h, huniq⟩ := finite_arc_exists_unique hβ ρ d hd
    (start i σ β E y).1 (start i σ β E y).2 T
  refine ⟨x, v, hz, ?_, h, huniq⟩
  have he := start_energy hσ hm
  unfold energy potential mass
  simp_rw [fun j => (hz j).1, fun j => (hz j).2]
  rw [← add_assoc]
  exact he

end Damping.Arcs
