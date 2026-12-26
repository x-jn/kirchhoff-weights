module

public import Weights.GlobalLimitDefect

@[expose] public section

/-!
# A defect gives a packet above every fixed frequency

Coordinatewise convergence and convergence of the nonlinear energy give
a precise alternative. Energy equality implies strong convergence.
A positive defect forces a packet with a uniform positive lower bound,
at every sufficiently late time for each prescribed frequency cutoff.
-/

noncomputable section
namespace Kirchhoff.Weights.Defect

open Filter Set
open scoped Topology

def gapSq (p q a b : ℕ → ℝ) (n : ℕ) : ℝ := (p n - a n)^2 + (q n - b n)^2

variable {p q a b : ℕ → ℝ}

theorem gapSq_nonneg (p q a b : ℕ → ℝ) (n : ℕ) : 0 ≤ gapSq p q a b n :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem gapSq_le (p q a b : ℕ → ℝ) (n : ℕ) :
    gapSq p q a b n ≤ 2 * (p n ^ 2 + q n ^ 2) + 2 * (a n ^ 2 + b n ^ 2) := by
  unfold gapSq
  linarith only [sq_nonneg (p n + a n),sq_nonneg (q n + b n)]

theorem Finite.gap (hp : Finite p q) (ha : Finite a b) : Summable (gapSq p q a b) :=
  Summable.of_nonneg_of_le (gapSq_nonneg _ _ _ _) (gapSq_le _ _ _ _)
    (((hp.1.add hp.2).mul_left 2).add ((ha.1.add ha.2).mul_left 2))

theorem gap_bound (hp : Finite p q) (ha : Finite a b) (F : Finset ℕ) :
    ∑' n, gapSq p q a b n ≤ ∑ n ∈ F, gapSq p q a b n +
      2 * (total p q - cut F p q) + 2 * (total a b - cut F a b) := by
  refine le_of_tendsto (hp.gap ha).hasSum ?_
  filter_upwards [eventually_ge_atTop F] with G hG
  have h₁ := (packet hG (hp.bound G)).1.trans (sub_le_sub (hp.bound G) le_rfl)
  have h₂ := (packet hG (ha.bound G)).1.trans (sub_le_sub (ha.bound G) le_rfl)
  have h₃ := Finset.sum_le_sum (s := G \ F) (fun n _ => gapSq_le p q a b n)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_sdiff_eq_sub hG] at h₃
  linarith only [h₁,h₂,h₃]

variable {ι : Type*} {l : Filter ι} {x v : ι → ℕ → ℝ} {E : ℝ}

theorem finite_gap_limit (hx : ∀ n, Tendsto (fun t => x t n) l (𝓝 (a n)))
    (hv : ∀ n, Tendsto (fun t => v t n) l (𝓝 (b n))) (F : Finset ℕ) :
    Tendsto (fun t => ∑ n ∈ F, gapSq (x t) (v t) a b n) l (𝓝 0) := by
  have h (n : ℕ) : Tendsto (fun t => gapSq (x t) (v t) a b n) l (𝓝 0) := by
    simpa [gapSq]
      using (((hx n).sub_const (a n)).pow 2).add (((hv n).sub_const (b n)).pow 2)
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum F (fun n _ => h n)

theorem trace_of_eq (hs : ∀ᶠ t in l, Finite (x t) (v t)) (ha : Finite a b)
    (hE : Tendsto (fun t => total (x t) (v t)) l (𝓝 (total a b)))
    (hx : ∀ n, Tendsto (fun t => x t n) l (𝓝 (a n)))
    (hv : ∀ n, Tendsto (fun t => v t n) l (𝓝 (b n))) :
    Tendsto (fun t => ∑' n, gapSq (x t) (v t) a b n) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall (fun _ =>
    hc.trans_le (tsum_nonneg (gapSq_nonneg _ _ _ _))),?_⟩
  intro ε hε
  obtain ⟨F,hF⟩ := (ha.limit.eventually
    (eventually_gt_nhds (show total a b - ε/8 < total a b by linarith))).exists
  have h₁ : total a b - cut F a b < ε/8 := by linarith only [hF]
  filter_upwards [hs,(hE.sub (cut_limit hx hv F)).eventually (eventually_lt_nhds h₁),
    (finite_gap_limit hx hv F).eventually (eventually_lt_nhds
      (show 0 < ε/2 by positivity))] with t ht hcut hgap
  exact (gap_bound ht ha F).trans_lt (by linarith only [h₁,hcut,hgap])

theorem escape_of_gap (hs : ∀ᶠ t in l, Finite (x t) (v t)) (ha : Finite a b)
    (hE : Tendsto (fun t => total (x t) (v t)) l (𝓝 E))
    (hx : ∀ n, Tendsto (fun t => x t n) l (𝓝 (a n)))
    (hv : ∀ n, Tendsto (fun t => v t n) l (𝓝 (b n))) (h : total a b < E) :
    ∃ c > 0, Escape.Escapes l x v c := by
  let δ := (E - total a b)/4
  have hδ : 0 < δ := div_pos (sub_pos.mpr h) (by norm_num)
  have h₀ := ((cut_nonneg ∅ a b).trans (ha.bound ∅)).trans h.le
  refine ⟨δ / (1+(E+1)),by positivity,?_⟩
  intro R
  obtain ⟨N,hN⟩ := exists_nat_gt R
  let F := Finset.range N
  have hcut : cut F a b < total a b + δ := (ha.bound F).trans_lt (lt_add_of_pos_right _ hδ)
  filter_upwards [hs,(cut_limit hx hv F).eventually (eventually_lt_nhds hcut),
    hE.eventually (eventually_gt_nhds (show E - δ < E by linarith)),
    hE.eventually (eventually_lt_nhds (lt_add_one E))] with t ht hF ht' ht''
  obtain ⟨G,hG,hGF⟩ := ((ht.limit.eventually (eventually_gt_nhds ht')).and
    (eventually_ge_atTop F)).exists
  refine ⟨G \ F,?_,?_⟩
  · intro n hn
    have hn' : N ≤ n := le_of_not_gt (fun h => (Finset.mem_sdiff.mp hn).2 (Finset.mem_range.mpr h))
    exact hN.le.trans ((Nat.cast_le.mpr hn').trans (le_add_of_nonneg_right zero_le_one))
  rw [div_le_iff₀' (show 0 < 1+(E+1) by positivity)]
  refine le_trans ?_ (packet hGF ((ht.bound G).trans ht''.le)).2
  dsimp only [δ] at *
  linarith only [hG,hF,h]

theorem dichotomy [l.NeBot] (hs : ∀ᶠ t in l, Finite (x t) (v t))
    (hE : Tendsto (fun t => total (x t) (v t)) l (𝓝 E))
    (hx : ∀ n, Tendsto (fun t => x t n) l (𝓝 (a n)))
    (hv : ∀ n, Tendsto (fun t => v t n) l (𝓝 (b n))) :
    Finite a b ∧ ((total a b = E ∧
       Tendsto (fun t => ∑' n, gapSq (x t) (v t) a b n) l (𝓝 0)) ∨
      (total a b < E ∧ ∃ c > 0, Escape.Escapes l x v c)) := by
  obtain ⟨ha,hle⟩ := lower_semicontinuity hs hE hx hv
  refine ⟨ha,?_⟩
  rcases hle.eq_or_lt with he|he
  · subst E
    exact Or.inl ⟨rfl,trace_of_eq hs ha hE hx hv⟩
  · exact Or.inr ⟨he,escape_of_gap hs ha hE hx hv he⟩

end Kirchhoff.Weights.Defect

