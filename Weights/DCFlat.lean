module

public import Weights.DCDefs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The quasi-analytic implication in the Denjoy–Carleman criterion

We propagate simultaneous bounds on the derivatives over real intervals.
The step from level `q + 1` to level `q` has radius `M q / M (q + 1) / (4 * B)`.
Divergence of the sum of the radii propagates every fixed level to the full line.

For related real-variable arguments see A. Rainer, *Ultradifferentiable extension
theorems: a survey*, §3, Lemma 3.2 (arXiv:2107.01061).
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights

open Filter
open scoped ContDiff

private theorem split_interval {x y R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (h : |y - x| ≤ R + r) :
    ∃ z : ℝ, |z - x| ≤ R ∧ |y - z| ≤ r := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  let z := max (x - R) (y - r)
  have hz₁ : x - R ≤ z := le_max_left _ _
  have hz₂ : y - r ≤ z := le_max_right _ _
  have hz₃ : z ≤ x + R := max_le (by linarith) (by linarith)
  have hz₄ : z ≤ y + r := max_le (by linarith) (by linarith)
  exact ⟨z, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Propagation of an arbitrary family of predicates with nonsummable step radii. -/
private theorem propagate_levels {P : ℕ → ℝ → Prop} {r : ℕ → ℝ}
    (hr : ∀ k, 0 ≤ r k) (hdiv : ¬ Summable r)
    (step : ∀ q x y, P (q + 1) x → |y - x| ≤ r q → P q y)
    (x : ℝ) (hx : ∀ q, P q x) (q : ℕ) (y : ℝ) : P q y := by
  let s (n : ℕ) := ∑ k ∈ Finset.range n, r k
  have hs (n : ℕ) : s (n + 1) = s n + r n := Finset.sum_range_succ _ _
  have hm : Monotone s := monotone_nat_of_le_succ fun n => by
    rw [hs]
    exact le_add_of_nonneg_right (hr n)
  have ht : Tendsto s atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hr).mp hdiv
  obtain ⟨N, hN, hq⟩ := ((ht.eventually (eventually_ge_atTop (|y - x| + s q))).and
    (eventually_ge_atTop q)).exists
  suffices ∀ z, |z - x| ≤ s N - s q → P q z from this y (le_sub_iff_add_le.mpr hN)
  clear hN y
  induction hq using Nat.decreasingInduction with
  | self =>
    intro z hz
    rw [sub_self, abs_nonpos_iff, sub_eq_zero] at hz
    exact hz.symm ▸ hx N
  | of_succ k hk ih =>
    intro z hz
    have h : |z - x| ≤ (s N - s (k + 1)) + r k := by
      rw [hs]
      linarith only [hz]
    obtain ⟨w, hw, hwz⟩ := split_interval (sub_nonneg.mpr (hm hk)) (hr k) h
    exact step k w z (ih w hw) hwz

/-- A real smooth function with Roumieu bounds for a positive log-convex sequence
is determined by its full jet at any one point if the quotient series diverges.
Neither normalization of the zeroth weight nor root growth is needed here. -/
theorem dc_flat_eq_zero (M : ℕ → ℝ) (hpos : ∀ k, 0 < M k)
    (hconv : ∀ k, M (k + 1) ^ 2 ≤ M k * M (k + 2))
    (hdiv : ¬ Summable (fun k : ℕ => M k / M (k + 1)))
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (B C : ℝ) (hB : 0 < B) (hC : 0 < C)
    (hb : ∀ k x, |iteratedDeriv k F x| ≤ C * B ^ k * M k)
    (hflat : ∃ x, ∀ k, iteratedDeriv k F x = 0) :
    ∀ y, F y = 0 := by
  let r (q : ℕ) := M q / M (q + 1) / (4 * B)
  let A (p : ℕ) := C * (2 * B) ^ p * M p
  let P (q : ℕ) (x : ℝ) := ∀ p, |iteratedDeriv p F x| ≤ A p / 2 ^ q
  have hr (q : ℕ) : 0 ≤ r q :=
    div_nonneg (div_nonneg (hpos q).le (hpos (q + 1)).le) (by positivity)
  have hrdiv : ¬ Summable r :=
    mt (summable_div_const_iff (f := fun q : ℕ => M q / M (q + 1))
      (by positivity : (4 * B : ℝ) ≠ 0)).mp hdiv
  have hrmono : Antitone r := by
    apply antitone_nat_of_succ_le
    intro k
    apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ 4 * B)
    rw [div_le_div_iff₀ (hpos _) (hpos _)]
    simpa only [sq] using hconv k
  have hA (p : ℕ) : 0 ≤ A p := mul_nonneg (by positivity) (hpos p).le
  have hhigh (p q : ℕ) (hp : q ≤ p) (z : ℝ) :
      |iteratedDeriv p F z| ≤ A p / 2 ^ q := by
    apply (hb p z).trans
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ C * B ^ p * M p * 2 ^ p := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp)
        (mul_nonneg (by positivity) (hpos p).le)
      _ = A p := by simp only [A, mul_pow]; ring
  -- The radius at level q suffices for each derivative order up to q.
  have hcost (p q : ℕ) (hp : p ≤ q) : A (p + 1) / 2 ^ q * r q ≤ A p / 2 ^ (q + 1) := by
    calc
      _ ≤ A (p + 1) / 2 ^ q * r p := mul_le_mul_of_nonneg_left (hrmono hp)
        (div_nonneg (hA _) (by positivity))
      _ = _ := by
        have hm := hpos (p + 1)
        dsimp only [A, r]
        rw [pow_succ (2 * B) p, pow_succ (2 : ℝ) q]
        field_simp
        ring
  have step (q : ℕ) (x y : ℝ) (hx : P (q + 1) x) (hy : |y - x| ≤ r q) : P q y := by
    -- Descend in p, bounding order p + 1 on the whole ball before applying the MVT.
    have low (p : ℕ) (hp : p ≤ q) :
        ∀ z ∈ Metric.closedBall x (r q), |iteratedDeriv p F z| ≤ A p / 2 ^ q := by
      induction hp using Nat.decreasingInduction with
      | self => exact fun z _ => hhigh q q le_rfl z
      | of_succ j hj ih =>
        intro z hz
        have hmv := (convex_closedBall x (r q)).norm_image_sub_le_of_norm_deriv_le
          (f := iteratedDeriv j F) (C := A (j + 1) / 2 ^ q)
          (fun w _ => hF.differentiable_iteratedDeriv j (by simp) w)
          (fun w hw => by rw [Real.norm_eq_abs, ← iteratedDeriv_succ]; exact ih w hw)
          (Metric.mem_closedBall_self (hr q)) hz
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
        have hdist : |z - x| ≤ r q := by
          simpa only [Metric.mem_closedBall, Real.dist_eq] using hz
        have hinc := hmv.trans ((mul_le_mul_of_nonneg_left hdist
          (div_nonneg (hA (j + 1)) (by positivity : 0 ≤ (2 : ℝ) ^ q))).trans
          (hcost j q hj.le))
        have hh := (abs_sub_abs_le_abs_sub _ _).trans hinc
        have he : A j / (2 : ℝ) ^ q =
            A j / 2 ^ (q + 1) + A j / 2 ^ (q + 1) := by
          rw [pow_succ]
          ring
        linarith only [hh, hx j, he]
    intro p
    rcases le_total q p with hp | hp
    · exact hhigh p q hp y
    · exact low p hp y (by simpa only [Metric.mem_closedBall, Real.dist_eq] using hy)
  obtain ⟨x, hx⟩ := hflat
  have hxP (q : ℕ) : P q x := by
    intro p
    rw [hx p, abs_zero]
    exact div_nonneg (hA p) (by positivity)
  intro y
  by_contra hne
  have hposy := abs_pos.mpr hne
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (C * M 0 / |F y|) (by norm_num : (1 : ℝ) < 2)
  have h := propagate_levels (P := P) hr hrdiv step x hxP q y 0
  simp only [iteratedDeriv_zero, A, pow_zero, mul_one] at h
  have hlt := (div_lt_iff₀ hposy).mp hq
  rw [mul_comm _ |F y|] at hlt
  exact hlt.not_ge ((le_div_iff₀ (by positivity)).mp h)

/-- Restriction of the real-line implication to the odd periodic class. -/
theorem DCSequence.quasiAnalytic_of_divergence {M : ℕ → ℝ} (hM : DCSequence M)
    (hdiv : ¬ Summable (fun k : ℕ => M k / M (k + 1))) : QuasiAnalytic M := by
  rintro F hF ⟨B, hB, C, hC, hb⟩ hflat
  exact dc_flat_eq_zero M hM.pos hM.convex hdiv F hF.1 B C hB hC hb hflat

end Kirchhoff.Weights
