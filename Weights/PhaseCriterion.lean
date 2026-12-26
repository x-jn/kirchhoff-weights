module

public import Weights.PhaseRaw
public import Unified.SelectTail

@[expose] public section

/-!
# A uniform, one-step criterion for the half-stay estimates

There is no factor equal to the length of a stay multiplying the
one-step tolerance. A geometric tail, an independently summable error
and the total variation of the moving period control the deep part.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Cascade.PassiveRoute
open Gevrey.MovingProduct Unified.Select Filter Finset
open scoped Topology Classical

variable {B q δ : ℝ}

theorem tail_with_error {A P : ℕ → Op} {E : ℕ → ℝ} {n : ℕ}
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hu : q < 1)
    (he : ∀ k, 0 ≤ E k) (hs : ∑ k ∈ range n, E k ≤ δ)
    (h : ∀ k < n, ‖A k - P k‖ ≤ B * q^k + E k) (D : ℕ) :
    ∑ k ∈ range (n-D), ‖A (D+k) - P (D+k)‖ ≤ B/(1-q)*q^D + δ := by
  have hw : ∑ k ∈ range (n-D), E (D+k) ≤ δ := by
    by_cases hd : D ≤ n
    · refine le_trans ?_ hs
      simpa only [zero_add] using
        subsum (e := E) he (r := 0) (n := n) (k := n-D) (Nat.zero_le D) (by omega)
    rw [Nat.sub_eq_zero_of_le (by omega : n ≤ D),range_zero,sum_empty]
    exact (sum_nonneg (fun _ _ => he _)).trans hs
  have hg := geometric_total (A := fun k => B*q^k) (U := (0:ℝ)) hB hq hu
    (fun k => by rw [sub_zero,Real.norm_of_nonneg (by positivity)]) D (n-D)
  refine le_trans ?_ (add_le_add hg hw)
  rw [← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  rw [sub_zero,Real.norm_of_nonneg (by positivity : 0 ≤ B*q^(D+k))]
  exact h _ (by have := mem_range.mp hk; omega)

theorem moving_tail {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    {A P : ι → ℕ → Op} {E : ι → ℕ → ℝ} {δ : ι → ℝ}
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hu : q < 1)
    (hd : Tendsto δ l (𝓝 0)) (he : ∀ x k, 0 ≤ E x k)
    (hs : ∀ x, ∑ k ∈ range (n x), E x k ≤ δ x)
    (h : ∀ x k, k < n x → ‖A x k - P x k‖ ≤ B * q^k + E x k) :
    Tail l n A P := by
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hu).comp
    (deep_fst l)).const_mul (B / (1-q))
  have hw := ht.add (hd.comp (deep_snd l))
  rw [mul_zero,zero_add] at hw
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw
    (fun _ => sum_nonneg fun _ _ => norm_nonneg _)
    (fun z => tail_with_error hB hq hu (he z.2) (hs z.2) (h z.2) z.1)

/-- The period array P is indexed by depth, so outgoing periods are
adjugates in reversed order. Neither determinant nor hyperbolicity of P
is part of the criterion. -/
structure Regular (d : HalfStay.Data) (a : Half) (P : ℕ → Op)
    (E : ℕ → ℝ) (B q δ : ℝ) : Prop where
  det : ∀ k < a.count, (a.A k).det = 1
  close : ∀ k < a.count, ‖a.A k - d.A k‖ ≤ δ
  flight : d.out → ‖a.flight - d.flight‖ ≤ δ
  tv : variation P 0 a.count ≤ δ
  nonneg : ∀ k, 0 ≤ E k
  sum : ∑ k ∈ range a.count, E k ≤ δ
  tail : ∀ k < a.count, ‖a.A k - P k‖ ≤ B * q^k + E k

variable {r : HalfStay.Route} {K : ℕ}

private def toleranceAt (L : ℕ) := 1 / ((L : ℝ) + 1)

private structure Probe (r : HalfStay.Route) (K : ℕ) (B q : ℝ) where
  i : Label
  j : ℕ
  s : ℕ
  n : ℕ
  L : ℕ
  U : ℕ → Op
  P : ℕ → Op
  E : ℕ → ℝ
  mem : j/2 ∈ bands K i
  long : L ≤ n
  good : Regular (r.data i j) (sample (r.data i j) U s n) P E B q (toleranceAt L)

/-- Uniform subproduct and accuracy bounds, valid before a schedule or
a truncation is fixed, for all labels in the finite type list. -/
theorem uniform_half (hr : Prepared r K)
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hu : q < 1) :
    ∀ᶠ A : ℝ in atTop, ∀ ε μ : ℝ, 0 < ε → 0 < μ →
      ∃ L : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (i : Label) (j s n : ℕ) (U P : ℕ → Op) (E : ℕ → ℝ),
      j/2 ∈ bands K i → L ≤ n →
      Regular (r.data i j) (sample (r.data i j) U s n) P E B q δ →
      Raw (r.data i j) (sample (r.data i j) U s n) A ε μ := by
  let l := comap (Probe.L (r := r) (K := K) (B := B) (q := q)) atTop
  have hl : Tendsto Probe.L l atTop := tendsto_comap
  have hn : Tendsto Probe.n l atTop := tendsto_atTop_mono (fun x => x.long) hl
  have hd : Tendsto (fun x => toleranceAt (Probe.L x)) l (𝓝 0) :=
    (show Tendsto toleranceAt atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).comp hl
  have hs : Samples l r K Probe.i Probe.j Probe.s Probe.n Probe.U := by
    refine ⟨fun x => x.mem,hn,Eventually.of_forall (fun x => x.good.det),?_,?_,?_⟩
    · intro t ht
      filter_upwards [hd.eventually (ge_mem_nhds ht)] with x hx k hk
      exact (x.good.close k hk).trans hx
    · intro t ht
      filter_upwards [hd.eventually (ge_mem_nhds ht)] with x hx ho
      exact (x.good.flight ho).trans hx
    · apply (moving_tail (n := Probe.n) (P := Probe.P) (E := Probe.E)
        (A := fun x => (sample (r.data x.i x.j) x.U x.s x.n).A) hB hq hu hd
        (fun x => x.good.nonneg) (fun x => x.good.sum) (fun x => x.good.tail)).variation_limit
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
        (fun _ => sum_nonneg fun _ _ => norm_nonneg _) (fun x => x.good.tv)
  filter_upwards [hs.raw hr] with A hA ε μ hε hμ
  obtain ⟨L,hL⟩ := (eventually_comap.mp (hA ε μ hε hμ)).exists
  refine ⟨L,toleranceAt L,by unfold toleranceAt; positivity,?_⟩
  intro i j s n U P E hj hlong hreg
  exact hL ⟨i,j,s,n,L,U,P,E,hj,hlong,hreg⟩ rfl

end Kirchhoff.Weights.Phase
