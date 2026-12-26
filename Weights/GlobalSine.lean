module

public import Weights.Statement
public import Weights.GlobalBound
public import Weights.GlobalLimit
public import Kirchhoff.PDE.Spatial
public import Kirchhoff.PDE.Parseval
public import Mathlib.Analysis.PSeries

@[expose] public section

/-! # From the uniform Galerkin bounds to a global Dirichlet evolution -/

noncomputable section
namespace Kirchhoff.Weights
open MeasureTheory Set Filter
open scoped Topology

variable {φ : ℝ → ℝ} {r : ℝ} {f g : ℝ → ℝ} {a b : ℕ → ℝ} {x v : ℝ → ℕ → ℝ}

theorem InitialEnergy.weighted (hd : InitialEnergy φ r f g) :
    WeightedEnergy φ r (fun n => freq n * coeff f n) (coeff g) := by
  simpa only [WeightedEnergy, mul_pow] using hd.2.2

theorem WeightedEnergy.moment (h : WeightedEnergy φ r a b) (hφ : IsWeight φ)
    (hr : 0 < r) : Summable (fun n => freq n * (a n ^ 2 + b n ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (freq_pos n).le
    (add_nonneg (sq_nonneg _) (sq_nonneg _))) ?_ h
  intro n
  have hn : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by have := freq_pos n; positivity)
    (Real.one_le_exp (mul_nonneg hr.le (hφ.1 _ hn)))

theorem WeightedEnergy.initial (h : WeightedEnergy φ r a b) (hφ : IsWeight φ)
    (hr : 0 < r) : Summable (fun n => a n ^ 2 + b n ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (Galerkin.input_dom hφ.1 hr) h

theorem WeightedEnergy.propagate (h : WeightedEnergy φ r a b)
    (hm : GlobalModes a b x v) {t : ℝ} (ht : 0 ≤ t) : WeightedEnergy φ r (x t) (v t) := by
  obtain ⟨L,_,hb⟩ := hm.bound (t+1) (by linarith)
  unfold WeightedEnergy at h ⊢
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (h.mul_left L)
  · have := freq_pos n
    positivity
  · have lf := freq_pos n
    rw [mul_left_comm L]
    exact mul_le_mul_of_nonneg_left (hb t ⟨ht, by linarith⟩ n) (by positivity)

/-- Absolute convergence for the displacement. -/
theorem displacement_summable (h : Summable (fun n => a n ^ 2)) :
    Summable (fun n => a n / freq n) := by
  have hp : Summable (fun n => 1 / freq n ^ 2) := by
    simpa only [freq, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine (h.add hp).of_norm_bounded fun n => ?_
  dsimp
  rw [abs_div, abs_of_pos (freq_pos n), div_eq_mul_one_div,
    show 1 / freq n ^ 2 = (1 / freq n)^2 by rw [div_pow,one_pow]]
  nlinarith [sq_nonneg (|a n| - 1 / freq n), sq_abs (a n)]

theorem ae_of_coeff_eq (hf : MemLp f 2 stringMeasure) (hg : MemLp g 2 stringMeasure)
    (h : ∀ n, coeff f n = coeff g n) : f =ᵐ[stringMeasure] g := by
  apply (hf.toLp_eq_toLp_iff hg).mp
  apply sineBasis.repr.injective
  refine lp.ext (funext fun n => ?_)
  rw [sineBasis_repr_toLp hf, sineBasis_repr_toLp hg, h n]

theorem GlobalModes.realize (hm : GlobalModes a b x v)
    (hs : Summable (fun n => a n ^ 2 + b n ^ 2)) :
    ∃ u w : ℝ → ℝ → ℝ, StringEvolution u w ∧
      ∀ t ≥ 0, ∀ n, freq n * coeff (u t) n = x t n ∧ coeff (w t) n = v t n := by
  have ha (t : ℝ) (ht : 0 ≤ t) := displacement_summable (hm.summable t ht)
  have hb (t : ℝ) (ht : 0 ≤ t) : Summable (fun n => v t n ^ 2) := by
    obtain ⟨L,_,hh⟩ := hm.bound (t+1) (by linarith)
    exact Summable.of_nonneg_of_le (fun n => sq_nonneg _)
      (fun n => (le_add_of_nonneg_left (sq_nonneg _)).trans (hh t ⟨ht,by linarith⟩ n))
      (hs.mul_left L)
  have hw (t : ℝ) : ∃ w : ℝ → ℝ, MemLp w 2 stringMeasure ∧
      (0 ≤ t → ∀ n, coeff w n = v t n) := by
    by_cases ht : 0 ≤ t
    · obtain ⟨w,hw,hc⟩ := exists_coeff (hb t ht)
      exact ⟨w,hw,fun _ => hc⟩
    · exact ⟨sine 0,memLp_sine 0,fun h => (ht h).elim⟩
  choose w hw hc using hw
  let u := reconstruct x
  have hu (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : coeff (u t) n = x t n / freq n :=
    coeff_sineSeries (ha t ht) n
  have hx (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : freq n * coeff (u t) n = x t n := by
    rw [hu t ht, mul_div_cancel₀ _ (freq_ne_zero n)]
  refine ⟨u,w,?_,fun t ht n => ⟨hx t ht n,hc t ht n⟩⟩
  intro t ht
  refine ⟨continuous_sineSeries (ha t ht),?_,?_,memLp_sineSeries (ha t ht),hw t,?_,?_⟩
  · simp [u,reconstruct,displacement,sineSeries]
  · simp [u,reconstruct,displacement,sineSeries]
  · simpa only [hx t ht] using hm.summable t ht
  · intro n
    constructor
    · rw [hc t ht]
      have d := (hm.dx t ht n).div_const (freq n)
      rw [mul_div_cancel_left₀ _ (freq_ne_zero n)] at d
      exact d.congr (fun s hs => hu s hs n) (hu t ht n)
    · simp only [hx t ht]
      have e : -(1 + ∑' j, x t j ^ 2) * freq n ^ 2 * coeff (u t) n =
          -freq n * (1 + ∑' j, x t j ^ 2) * x t n := by
        calc
          _ = -freq n * (1 + ∑' j, x t j ^ 2) * (freq n * coeff (u t) n) := by ring
          _ = _ := by rw [hx t ht]
      rw [e]
      exact (hm.dv t ht n).congr (fun s hs => hc s hs n) (hc t ht n)

end Kirchhoff.Weights
