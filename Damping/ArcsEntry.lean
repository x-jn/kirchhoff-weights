module

public import Damping.ArcsFrame
public import Damping.ArcsLift

@[expose] public section

/-!
# Uniform input comparison at a fixed passive state

The reference energy need not be the actual total energy. The input
error consists of the frequency and drag tolerance, the total energy
error and the passive contribution to the quadratic moment.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff
open Kirchhoff.Gevrey.EventDiff

def entrySize (β E m : ℝ) := liftFactor β E m + (β+E+3) / m

variable {β E E' X V m σ ε D r : ℝ}

theorem entrySize_bounds (hβ : 0 ≤ β) (hE : 0 ≤ E) (hm : 0 < m) :
    1 ≤ entrySize β E m ∧ liftFactor β E m ≤ entrySize β E m ∧
    liftError β E m ≤ entrySize β E m ∧ (β+E+3)/m ≤ entrySize β E m := by
  have hf := liftFactor_le hβ hE hm
  have ha : liftError β E m ≤ liftFactor β E m :=
    le_add_of_nonneg_left (add_nonneg zero_le_one
      (div_nonneg (marginFactor_nonneg hβ hE) hm.le))
  have hl : 0 ≤ (β+E+3)/m := by positivity
  have hu : liftFactor β E m ≤ entrySize β E m := le_add_of_nonneg_right hl
  exact ⟨hf.trans hu, hu, ha.trans hu, le_add_of_nonneg_left (zero_le_one.trans hf)⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {i : ι} {x y : Modal.Mark.Chart ι}

/-- Both input differences are measured before dropping target
coordinates. The omitted entry i is ignored. -/
theorem section_entry (hn : Fintype.card ι ≤ 3) (hσ : |σ| = 1)
    (hβ : 0 ≤ β) (hE : 0 ≤ E) (hm : 0 < m) (hD : 0 ≤ D)
    (he : ε ≤ 1) (hsmall : (β+E+3)*ε ≤ m^2/2)
    (hx : m^2 ≤ Modal.Mark.margin β E 0 0 i x) (hy : m^2 ≤ Modal.Mark.margin β E 0 0 i y)
    (hd : ∀ j, j ≠ i → ‖x j - y j‖ ≤ D)
    (hX : |X| ≤ ε) (hV : |V + (E-E')| ≤ ε) :
    Entry (entrySize β E m * ε) (entrySize β E m * D)
      (sectionLift i σ β E' X V x) (sectionLift i σ β E' X V y)
      (start i σ β E x) (start i σ β E y) := by
  obtain ⟨h₁,h₂,h₃⟩ := sectionLift_mixed hn hσ hβ hE hm hD he hsmall hx hy hd hX hV
  obtain ⟨hs,hf,hl,ha⟩ := entrySize_bounds hβ hE hm
  have hε := (abs_nonneg _).trans hX
  have hε' := mul_le_mul_of_nonneg_right ha hε
  have hD' := mul_le_mul_of_nonneg_right hf hD
  refine ⟨(sectionLift_small hσ hβ hE hm he hsmall hx hX hV).trans hε',
    (sectionLift_small hσ hβ hE hm he hsmall hy hX hV).trans hε',
    h₁.trans hD', h₃.trans hD', h₂.trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_right hl hε) (le_mul_of_one_le_left hD hs)
    hD (mul_nonneg (zero_le_one.trans hs) hε)


end Damping.Arcs

namespace Damping.Arcs

open Set Kirchhoff

variable {ι : Type*} {B A : Finset ι} {β E E' H T r σ m ε D : ℝ}
  {W L ρ d η : ι → ℝ} {x v X V y w Y U : ι → ℝ → ℝ}

/-- Second moment of the input. With W = λ² this is N₂. -/
def quadratic (B : Finset ι) (W : ι → ℝ) (x v : ι → ℝ → ℝ) :=
  ∑ i ∈ B, W i * (x i 0 ^ 2 + v i 0 ^ 2)

def inputError (B : Finset ι) (W : ι → ℝ) (x v : ι → ℝ → ℝ) (r E E' : ℝ) :=
  r + |E'-E| + quadratic B W x v

theorem quadratic_mass (hW : ∀ i ∈ B, 1 ≤ W i) (x v : ι → ℝ → ℝ) :
    mass B x 0 + mass B v 0 ≤ quadratic B W x v := by
  rw [mass, mass, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => le_mul_of_one_le_left
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hW _ hi)

theorem inputError_bounds (hW : ∀ i ∈ B, 1 ≤ W i) (hr : 0 ≤ r)
    (hε : inputError B W x v r E E' ≤ ε) :
    r ≤ ε ∧ |mass B x 0| ≤ ε ∧ |mass B v 0 + (E-E')| ≤ ε := by
  have hX := mass_nonneg B x 0
  have hV := mass_nonneg B v 0
  have hQ := quadratic_mass hW x v
  unfold inputError at hε
  refine ⟨by linarith [abs_nonneg (E'-E)], ?_, (abs_add_le _ _).trans ?_⟩
  · rw [abs_of_nonneg hX]
    linarith [abs_nonneg (E'-E)]
  · rw [abs_of_nonneg hV, abs_sub_comm E E']
    linarith


variable [DecidableEq ι]

structure SignedEntry (B A : Finset ι) (W : ι → ℝ) (β E E' r σ m ε D : ℝ)
    (x v X V y w Y U : ι → ℝ → ℝ) (i : A)
    (a b : Modal.Mark.Chart ↥A) : Prop where
  weight : ∀ j ∈ B, 1 ≤ W j
  sign : |σ| = 1
  reference : 0 ≤ E
  margin : 0 < m
  difference : 0 ≤ D
  chart : ∀ j, j ≠ i → ‖a j - b j‖ ≤ D
  first : m^2 ≤ Modal.Mark.margin β E 0 0 i a
  second : m^2 ≤ Modal.Mark.margin β E 0 0 i b
  error : inputError B W x v r E E' ≤ ε
  one : ε ≤ 1
  small : (β+E+3)*ε ≤ m^2/2
  lift : sample A x v 0 = sectionLift i σ β E' (mass B x 0) (mass B v 0) a
  lift' : sample A X V 0 = sectionLift i σ β E' (mass B X 0) (mass B V 0) b
  ideal : sample A y w 0 = start i σ β E a
  ideal' : sample A Y U 0 = start i σ β E b

variable {i : A} {a b : Modal.Mark.Chart ↥A}

theorem SignedEntry.entry (h : SignedEntry B A W β E E' r σ m ε D x v X V y w Y U i a b)
    (p : Frame B A β H T r W L ρ d η x v X V y w Y U) :
    r ≤ entrySize β E m * ε ∧ mass B x 0 ≤ entrySize β E m * ε ∧
    Entry (entrySize β E m * ε) (entrySize β E m * D)
      (sample A x v 0) (sample A X V 0) (sample A y w 0) (sample A Y U 0) := by
  obtain ⟨hr,hX,hV⟩ := inputError_bounds h.weight p.first.scale h.error
  have hz := le_mul_of_one_le_left (p.first.scale.trans hr)
    (entrySize_bounds p.first.beta.le h.reference h.margin).1
  refine ⟨hr.trans hz, ((le_abs_self _).trans hX).trans hz, ?_⟩
  have hn : Fintype.card ↥A ≤ 3 := by simpa using p.card
  have hv : mass B V 0 = mass B v 0 :=
    Finset.sum_congr rfl fun k hk => by rw [(p.fixed k hk).2]
  rw [h.lift, h.lift', h.ideal, h.ideal', p.fixed_X, hv]
  exact section_entry hn h.sign p.first.beta.le h.reference h.margin h.difference
    h.one h.small h.first h.second h.chart hX hV

end Damping.Arcs
