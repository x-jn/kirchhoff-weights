module

public import Weights.DomainChartTransfer
public import Weights.DomainChartGood
public import Weights.DomainPatchEvaluation

/-!
# Finite parametrices in a smooth chart

At positive depth, integration of a transport solution exchanges a source
integral for a smooth term at fixed radius and two source integrals at the
next depth. At the chosen final depth the integrand, extended by zero, is
jointly smooth to the prescribed finite order.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart.Patch

open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace

variable {d k j : ℕ} {ν : Measure (Space d)}
  {G : Space d → Space d →L[ℝ] Space d} {b : Space d → Space d}
  {V : Set (Space d)} {a x : Space d} {R : Radial G V a} (P : Patch R)
  {A F : Space d × Space d → ℝ} {u : ℕ → Lp ℝ 2 ν}

theorem terminal_eval (hν : ν P.K ≠ ⊤) (ha : ContDiffOn ℝ ∞ A R.D)
    (hg : ContDiffOn ℝ ∞ G V) (hp : ∀ z ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G z u,u⟫)
    (hj : k+d < 2*j-1) (u : ℕ → Lp ℝ 2 ν) (x : Space d) :
    Tendsto (P.tail j A (u 0) x) (𝓝[>] 0)
      (𝓝 ((P.integralEval hν ha hg hp (Domains.Radial.profile j) hj).value u x)) := by
  have hc := P.continuous_scaledAvg hν ha hg hp (Domains.Radial.profile j)
    (m := 2*j-1-d) (by omega) (u 0) x
  have h := (intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable 0 P.radius)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).continuousAt
  refine h.continuousWithinAt.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds P.radius_pos)]
    with r hr hr'
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le (le_of_lt hr')] at hs
  have hs' := lt_of_lt_of_le (show 0 < r from hr) hs.1
  rw [sourceMean, factor_eq (by omega : 0 < j) hs',
    P.scaledAvg_eq _ _ (by omega : d ≤ 2*j-1) _ _ hs']

private theorem primitive_eval_aux (hν : ν P.K ≠ ⊤) (ho : IsOpen V)
    (hg : ContDiffOn ℝ ∞ G V) (hb : ContDiffOn ℝ ∞ b V)
    (hs : ∀ z ∈ V, ∀ u v, ⟪G z u,v⟫ = ⟪u,G z v⟫)
    (hp : ∀ z ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G z u,u⟫)
    (n : ℕ) (hn : k+d+2 ≤ n+j) (hj : 0 < j) (hf : ContDiffOn ℝ ∞ F R.D) :
    ∃ H : Evaluation ν k, ∀ u : ℕ → Lp ℝ 2 ν, WeakTower ν V G b u →
      ∀ x ∈ P.U, P.Good x u →
        Tendsto (P.tail j F (u 0) x) (𝓝[>] 0) (𝓝 (H.value u x)) := by
  induction n generalizing j F with
  | zero =>
    have he : k+d < 2*j-1 := by omega
    exact ⟨_, fun u _ x _ _ => P.terminal_eval hν hf hg hp he u x⟩
  | succ n ih =>
    obtain ⟨A,ha,hsource⟩ := R.amplitude_succ hg hb hs hj hf
    have hn' : k+d+2 ≤ n+(j+1) := by omega
    obtain ⟨H₁,h₁⟩ := ih hn' (Nat.succ_pos j) (smooth_applyY R.open_D R.sub_D hg hb ha)
    obtain ⟨H₂,h₂⟩ := ih hn' (Nat.succ_pos j) ha
    let θ := Domains.Radial.profile j
    let H := Evaluation.scale (P.radius ^ (2*j)) (P.avgEval k hν ha θ P.radius_pos)
    refine ⟨H.sub (Evaluation.scale (1/2) (H₁.sub H₂.shift)), ?_⟩
    intro u hu x hx hx'
    have hl := h₁ u hu x hx hx'
    have hr := h₂ _ hu.shift x hx hx'.shift
    have ht := (tendsto_const_nhds (x := H.value u x)).sub ((hl.sub hr).const_mul (1/2))
    have he := ht.sub (hx'.tendsto hj ha θ)
    rw [sub_zero] at he
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds P.radius_pos)]
      with r hr hr'
    rw [P.tail_eq hν ho hg hb hs ha hf hsource hr (le_of_lt hr') hx hu]
    simp only [H, θ, Evaluation.scale, avgEval, Evaluation.entry, mul_one, div_eq_inv_mul]

theorem primitive_eval (k : ℕ) (hν : ν P.K ≠ ⊤) (ho : IsOpen V)
    (hg : ContDiffOn ℝ ∞ G V) (hb : ContDiffOn ℝ ∞ b V)
    (hs : ∀ z ∈ V, ∀ u v, ⟪G z u,v⟫ = ⟪u,G z v⟫)
    (hp : ∀ z ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G z u,u⟫)
    (hj : 0 < j) (hf : ContDiffOn ℝ ∞ F R.D) :
    ∃ H : Evaluation ν k, ∀ u : ℕ → Lp ℝ 2 ν, WeakTower ν V G b u →
      ∀ x ∈ P.U, P.Good x u →
        Tendsto (P.tail j F (u 0) x) (𝓝[>] 0) (𝓝 (H.value u x)) :=
  P.primitive_eval_aux hν ho hg hb hs hp (k+d+2) (by omega) hj hf

theorem tail_zero (j : ℕ) (u : Lp ℝ 2 ν) (x : Space d) (r : ℝ) :
    P.tail j (fun _ => 0) u x r = 0 := by
  simp [tail, sourceMean, avg, kernel, truncate]

theorem leading_eq (hν : ν P.K ≠ ⊤) (ho : IsOpen V)
    (hg : ContDiffOn ℝ ∞ G V) (hb : ContDiffOn ℝ ∞ b V)
    (hs : ∀ z ∈ V, ∀ u v, ⟪G z u,v⟫ = ⟪u,G z v⟫)
    (ha : ContDiffOn ℝ ∞ A R.D) (hsource : ∀ z ∈ R.D, R.source b 0 A z = 0)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ P.radius) (hx : x ∈ P.U)
    (hu : WeakTower ν V G b u) :
    P.avg A Domains.Radial.base (u 0) x r =
      P.avg A Domains.Radial.base (u 0) x P.radius -
        (1/2) * (P.tail 1 (applyY G b A) (u 0) x r - P.tail 1 A (u 1) x r) := by
  have h := P.tail_eq hν ho hg hb hs ha (contDiffOn_const (c := (0 : ℝ))) hsource hr hr' hx hu
  rw [P.tail_zero, eq_comm, sub_eq_zero] at h
  simpa only [Nat.mul_zero, pow_zero, one_mul, Nat.zero_add, mul_one, div_eq_inv_mul, Domains.Radial.profile] using h.symm

theorem leading_eval (k : ℕ) (hν : ν P.K ≠ ⊤) (ho : IsOpen V)
    (hg : ContDiffOn ℝ ∞ G V) (hb : ContDiffOn ℝ ∞ b V)
    (hs : ∀ z ∈ V, ∀ u v, ⟪G z u,v⟫ = ⟪u,G z v⟫)
    (hp : ∀ z ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G z u,u⟫)
    (ha : ContDiffOn ℝ ∞ A R.D) (hsource : ∀ z ∈ R.D, R.source b 0 A z = 0) :
    ∃ H : Evaluation ν k, ∀ u : ℕ → Lp ℝ 2 ν, WeakTower ν V G b u →
      ∀ x ∈ P.U, P.Good x u →
        Tendsto (P.avg A Domains.Radial.base (u 0) x) (𝓝[>] 0) (𝓝 (H.value u x)) := by
  obtain ⟨H₁,h₁⟩ := P.primitive_eval k hν ho hg hb hs hp Nat.one_pos
    (smooth_applyY R.open_D R.sub_D hg hb ha)
  obtain ⟨H₂,h₂⟩ := P.primitive_eval k hν ho hg hb hs hp Nat.one_pos ha
  let H := P.avgEval k hν ha Domains.Radial.base P.radius_pos
  refine ⟨H.sub (Evaluation.scale (1/2) (H₁.sub H₂.shift)), ?_⟩
  intro u hu x hx hx'
  have hl := h₁ u hu x hx hx'
  have hr := h₂ _ hu.shift x hx hx'.shift
  have ht := (tendsto_const_nhds (x := H.value u x)).sub ((hl.sub hr).const_mul (1/2))
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds P.radius_pos)]
    with r hr hr'
  exact (P.leading_eq hν ho hg hb hs ha hsource hr (le_of_lt hr') hx hu).symm

end Kirchhoff.Weights.Domains.Chart.Patch
