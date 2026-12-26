module

public import Unified.CutChartRates
public import Unified.CutChartTail
public import Unified.CutChartLabel

@[expose] public section

/-!
# The signed reference and the measured moving orbit

All stages use the same four continuation domains. At the last edge
the error is the sum of the exponential approach to its marked end
and the physical frequency displacement in that edge's time unit.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.Factors Cascade.EdgeTypes Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Metric Restore
open Forecast (Parameter)
open Forecast.Native (initial vertex pairRates)
open UniformInverse.Profile (distance)

variable {p M s : ℕ} [NeZero p] {a f g β E δ D μ R W : ℝ} {V : Set Key}
    {B : Fin 4 → Return} {y : Key → Pair} {T : Key → ℝ}
    {m : MovingMarks β E B V y T} {P : CutAssembly.System a f g β E y T}
    {X : Four m P} {b : Values p} {q : Parameter} {ω : Label → ℝ}
    {S₀ H : ℕ → ℝ} {u : ℕ → ℕ} {d : Bool}

/-- Local comparison with an arbitrary uniform displacement budget. -/
theorem signedValue_chart (h : Room X δ D) (ha : 1 ≤ a) (hR : 0 < R)
    (hsmall : W / R ≤ δ) (hf : ∀ u, (P u).b.frame = CutFrame.frame u)
    (hb : ∀ n, Profile.factors b n ∈ closedBall (1 : Profile.Quad) δ)
    (hw : ∀ i, |ω i - R * Ω a f g b i| ≤ W)
    (hμ : μ ≤ δ) (hq : q ∈ closedBall (β,E) δ)
    (M : ℕ) (i : ℤ) (j : S (atIndex p (tags (signs P)) M)) :
    let t := tags (signs P)
    let k := atIndex p t M
    let d := Restore.side i
    let n := M + d.toNat
    let z := m.state (vertex a f g (Fin.ofNat 4 n)) (q,pairRates ω R a n)
    ‖signedValue b X hf k i q j -
      initial n (Modal.reflectPairs (markSign (signs P) k d) z) (kept p t M d j)‖ ≤
      D * (Real.exp (-μ * distance i) + W / Damping.Waits.freq R a (M/4)) := by
  intro t k d n z
  have ha' := zero_lt_one.trans_le ha
  have hW := (abs_nonneg _).trans (hw (low M))
  have hε : W / (R * a ^ (M/4)) ≤ δ :=
    (div_le_div_of_nonneg_left hW hR
      (le_mul_of_one_le_right hR.le (one_le_pow₀ ha))).trans hsmall
  have h₁ := signedValue_tail h ha' hf hb hμ hq k
    (chartRates_error ha' hR hw t M) hε i j
  rw [movingPoint_chart ha' hR, included_initial] at h₁
  exact h₁

/-- The chart hypothesis for the physical periodic comparison. It
holds for every signed slice with the prescribed final-edge stamp. -/
theorem signed_chart (h : Room X δ D) (ha : 1 ≤ a) (hR : 0 < R)
    (hsmall : 1 / R ≤ δ) (hf : ∀ u, (P u).b.frame = CutFrame.frame u)
    (hb : ∀ n, Profile.factors b n ∈ closedBall (1 : Profile.Quad) δ)
    (hw : ∀ i, |ω i - R * Ω a f g b i| ≤ 1)
    (hμ : μ ≤ δ) (hq : q ∈ closedBall (β,E) δ)
    (hn : (signedClock P p (M+1) S₀ H u).mark s = M + d.toNat) :
    let c := signedClock P p (M+1) S₀ H u
    let n := M + d.toNat
    let k := atIndex p (tags (signs P)) M
    let z := m.state (vertex a f g (Fin.ofNat 4 n)) (q,pairRates ω R a n)
    ∀ e : Fin (M+1), ∀ i : c.Time e, e.val = M → c.stamp e i = s →
      ∀ j : c.Axis e, ‖signedValue b X hf (c.m.kind e) i.val q j -
        initial n (Modal.reflectPairs (markSign (signs P) k d) z) (c.label e i j)‖ ≤
        D * (Loss.modelGap μ (c.center M + c.out M) s + (Damping.Waits.freq R a (M/4))⁻¹) := by
  intro c n k z e i he hi j
  have he' : e = Fin.last M := Fin.ext he
  subst e
  subst s
  have hd : Restore.side i.val = d := by
    have hm := (c.mark_stamp (Fin.last M) i).symm.trans hn
    have hb' : ∀ x y : Bool, x.toNat = y.toNat → x = y := by decide
    exact hb' _ _ (Nat.add_left_cancel hm)
  subst d
  have h₁ := signedValue_chart h ha hR hsmall hf hb hw hμ hq M i.val j
  rw [c.chart_distance (Fin.last M) i, one_div] at h₁
  exact h₁

end Kirchhoff.Unified.Stage
