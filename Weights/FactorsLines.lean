module

public import Kirchhoff.Cascade.Factors
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Correlated factors for the two families

Logarithmic coordinates consist of one real number per generation residue
and one global offset for the G family. The parameter space has dimension
p + 1. Its image in the full array of 2p frequencies is typically null,
so the exclusions must be proved in the smaller space itself.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.Letter Cascade.Factors MeasureTheory MeasureTheory.Measure
open Set Filter Function

/-- The coordinate indexed by none is the global G offset. -/
abbrev Param (p : ℕ) := Option (Fin p) → ℝ

variable {p K : ℕ} {lo hi a f g : ℝ}

/-- A linear functional on the logarithmic parameter array. -/
def level (z : Param p) (i : Fin p × Letter) : ℝ :=
  z (some i.1) + if i.2 = G then z none else 0

def factors (z : Param p) : Values p := fun i => Real.exp (level z i)

theorem continuous_factors : Continuous (factors (p := p)) := by
  refine continuous_pi fun i => ?_
  simp only [factors, level]
  split <;> fun_prop

theorem factors_pos (z : Param p) (i) : 0 < factors z i := Real.exp_pos _

theorem common_ratio (z : Param p) (j : Fin p) :
    factors z (j,G) = Real.exp (z none) * factors z (j,F) := by
  simp [factors, level, Real.exp_add, mul_comm]

def neighborhood (p : ℕ) (lo hi : ℝ) : Set (Param p) :=
  {z | Real.exp (z none) ∈ Ioo lo hi} ∩ (factors ⁻¹' box lo hi)

theorem open_neighborhood (p : ℕ) (lo hi : ℝ) :
    IsOpen (neighborhood p lo hi) :=
  (isOpen_Ioo.preimage (continuous_apply none).rexp).inter
    ((isOpen_box lo hi).preimage continuous_factors)

theorem neighborhood_pos (p : ℕ) (hlo : lo < 1) (hhi : 1 < hi) :
    0 < volume (neighborhood p lo hi) := by
  refine (open_neighborhood p lo hi).measure_pos volume ?_
  refine ⟨0, ?_, fun i => ?_⟩
  · simpa using (show (1:ℝ) ∈ Ioo lo hi from ⟨hlo, hhi⟩)
  · simpa [factors, level] using (show (1:ℝ) ∈ Ioo lo hi from ⟨hlo, hhi⟩)

theorem level_line (z d : Param p) (r : ℝ) (i) :
    level (z + r • d) i = level z i + r * level d i := by
  simp only [level, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split <;> ring

theorem fixed (z d : Param p) (i) (hi : level d i = 0) (r : ℝ) :
    factors (z + r • d) i = factors z i := by
  simp [factors, level_line, hi]

theorem moves (z d : Param p) (i) (hi : level d i = 1) :
    Injective fun r : ℝ => factors (z + r • d) i := by
  intro x y h
  simpa [level_line, hi] using (Real.exp_injective h)

/-- This form of Fubini permits any test-specific direction. -/
theorem ae_avoid_line (d : Param p) {s : Set (Param p)} (hm : MeasurableSet s)
    (hc : ∀ z : Param p, Set.Countable {r : ℝ | z + r • d ∈ s}) :
    ∀ᵐ z ∂volume, z ∉ s := by
  have hcont : Continuous (fun x : Param p × ℝ => x.1 + x.2 • d) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have hq : ∀ᵐ z : Param p ∂volume, ∀ᵐ r : ℝ ∂volume, z + r • d ∉ s := by
    refine Eventually.of_forall fun z => ?_
    rw [ae_iff]
    simp only [not_not]
    exact (hc z).measure_zero volume
  have hm' : MeasurableSet {x : Param p × ℝ | x.1 + x.2 • d ∉ s} :=
    hm.compl.preimage hcont.measurable
  obtain ⟨r, hr⟩ := ((ae_ae_comm (p := fun z r => z + r • d ∉ s) hm').mp hq).exists
  rw [← map_add_right_ae (volume : Measure (Param p)) (r • d), eventually_map]
  exact hr

def oneGeneration (i : Fin p) : Param p := fun r => if r = some i then 1 else 0

def changeRatio (i : Fin p × Letter) : Param p := fun r =>
  if i.2 = G then (if r = none then 1 else if r = some i.1 then 0 else -1)
  else if r = none then -1 else if r = some i.1 then 1 else 0

@[simp] theorem oneGeneration_self (i : Fin p × Letter) :
    level (oneGeneration i.1) i = 1 := by simp [level, oneGeneration]

theorem oneGeneration_other {i j : Fin p × Letter} (h : i.1 ≠ j.1) :
    level (oneGeneration i.1) j = 0 := by simp [level, oneGeneration, h.symm]

@[simp] theorem changeRatio_self (i : Fin p × Letter) :
    level (changeRatio i) i = 1 := by
  rcases i with ⟨i,_|_⟩ <;> simp [level, changeRatio]

theorem changeRatio_other {i j : Fin p × Letter} (h : i ≠ j)
    (hl : i.2 = j.2 ∨ i.1 = j.1) : level (changeRatio i) j = 0 := by
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩ <;>
    simp [level, changeRatio] at h hl ⊢ <;> simp_all [ne_comm]
  rw [ite_eq_right (Ne.symm h)]
  ring

theorem separate {i j : Fin p × Letter} (h : i ≠ j) :
    ∃ d : Param p, level d i = 1 ∧ level d j = 0 := by
  by_cases he : i.1 = j.1
  · exact ⟨_, changeRatio_self i, changeRatio_other h (.inr he)⟩
  · exact ⟨_, oneGeneration_self i, oneGeneration_other he⟩

variable [NeZero p]

theorem ae_distinct (ha : 0 < a) (hf : 0 < f) (hfg : f < g)
    {i j : Label} (h : slot p i ≠ slot p j) :
    ∀ᵐ z : Param p ∂volume, Ω a f g (factors z) i ≠ Ω a f g (factors z) j := by
  obtain ⟨d, hi, hj⟩ := separate h
  have hc (k : Label) : Continuous (fun z : Param p => Ω a f g (factors z) k) :=
    (continuous_Ω a f g k).comp continuous_factors
  refine ae_avoid_line d (measurableSet_eq_fun (hc i).measurable (hc j).measurable) ?_
  intro z
  apply Set.Subsingleton.countable
  intro x hx y hy
  have hd := hf.trans_le (base_bounds hfg i.2).1
  simp only [Ω, mem_ofPred_eq, fixed z d _ hj] at hx hy
  exact moves z d _ hi (mul_left_cancel₀ (mul_pos (pow_pos ha i.1) hd).ne' (hx.trans hy.symm))

theorem ae_injective (ha : 1 < a) (hf : 0 < f) (hfg : f < g) :
    ∀ᵐ z : Param p ∂volume, Injective (Ω a f g (factors z)) := by
  have ht : ∀ᵐ z : Param p ∂volume, ∀ i j : Label, slot p i ≠ slot p j →
      Ω a f g (factors z) i ≠ Ω a f g (factors z) j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun hij => ?_
    exact ae_distinct (zero_lt_one.trans ha) hf hfg hij
  filter_upwards [ht] with z h
  intro i j he
  have hs : slot p i = slot p j := by_contra fun hn => h i j hn he
  have hd : i.2 = j.2 := congrArg (fun s : Fin p × Letter => s.2) hs
  have h1 := factors_pos z (slot p j)
  have h2 := hf.trans_le (base_bounds hfg j.2).1
  rw [Ω, Ω, hs, hd] at he
  exact Prod.ext ((pow_right_strictMono₀ ha).injective
    (mul_right_cancel₀ h2.ne' (mul_right_cancel₀ h1.ne' he))) hd

/-- The directions need not be shared between different tests. -/
def Free (p : ℕ) [NeZero p] (i : Label) (A : Finset Label) : Prop :=
  ∃ d : Param p, level d (slot p i) = 1 ∧ ∀ k ∈ A, level d (slot p k) = 0

/-- Keeping the active factors fixed and moving the spectator suffices,
even for bad sets defined only on the admissible box. -/
theorem ae_avoid (ha : 0 < a) (hf : 0 < f) (hfg : f < g)
    {i : Label} {A : Finset Label} (hfree : Free p i A)
    {r : ℝ} (hr : 0 < r) {bad : Values p → Set ℝ}
    (hc : ∀ b ∈ box lo hi, (bad b).Countable)
    (he : ∀ b ∈ box lo hi, ∀ b' ∈ box lo hi,
      (∀ j ∈ A, b (slot p j) = b' (slot p j)) → bad b = bad b')
    (hM : MeasurableSet {b : box (p := p) lo hi | r * Ω a f g b.val i ∈ bad b.val}) :
    ∀ᵐ z : Param p ∂volume, factors z ∈ box lo hi →
      r * Ω a f g (factors z) i ∉ bad (factors z) := by
  obtain ⟨d, hd, hfix⟩ := hfree
  let S := {b : Values p | r * Ω a f g b i ∈ bad b}
  have hs : MeasurableSet (box lo hi ∩ S) := by
    rw [← Subtype.image_preimage_coe, (MeasurableEmbedding.subtypeVal
      (isOpen_box lo hi).measurableSet).measurableSet_image]
    exact hM
  suffices ht : ∀ᵐ z : Param p ∂volume, z ∉ factors ⁻¹' (box lo hi ∩ S) from
    ht.mono fun _ hn h1 h2 => hn ⟨h1, h2⟩
  apply ae_avoid_line d (hs.preimage continuous_factors.measurable)
  intro z
  let u (t : ℝ) := factors (z + t • d)
  by_cases hx : ∃ x : ℝ, u x ∈ box lo hi
  · obtain ⟨x, hx⟩ := hx
    have hpos := hf.trans_le (base_bounds hfg i.2).1
    have hni : r * a ^ i.1 * base f g i.2 ≠ 0 :=
      (mul_pos (mul_pos hr (pow_pos ha _)) hpos).ne'
    have hinj : Injective (fun t => r * Ω a f g (u t) i) := by
      intro s t hh
      change r * Ω a f g (u s) i = r * Ω a f g (u t) i at hh
      simp only [Ω, ← mul_assoc] at hh
      exact moves z d _ hd (mul_left_cancel₀ hni hh)
    refine ((hc (u x) hx).preimage hinj).mono ?_
    intro t ht
    change u t ∈ box lo hi ∩ S at ht
    have hb : bad (u t) = bad (u x) := by
      apply he (u t) ht.1 (u x) hx
      intro j hj
      exact (fixed z d _ (hfix j hj) t).trans (fixed z d _ (hfix j hj) x).symm
    have hρ : r * Ω a f g (u t) i ∈ bad (u t) := ht.2
    rw [hb] at hρ
    exact hρ
  · refine Set.countable_empty.mono ?_
    exact fun t ht => False.elim (hx ⟨t, ht.1⟩)

end Kirchhoff.Weights.Coupled
