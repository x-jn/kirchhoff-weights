module

public import Unified.ForecastTimerCut
public import Unified.ForecastTimerRates

@[expose] public section

/-!
# A common return window for physical periods

The bound separates the change of the physical rates and energy
from the exponentially small discrepancy of a cut visit at its
nominal parameters. In particular, the two small radii can be
fixed before the displacement bound and all waiting times.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Native

open Cascade Cascade.Factors
open Cascade.MarkTemplates (Key Return)
open Weights.CutReference (Four MovingMarks Room rates)
open Weights.Old (visitPeriod inputs)
open Weights.Coupled (nativePeriod)
open Stage.Restore (Clock side)
open Select (physicalRates actualQuad)
open Metric Set

variable {p M : ℕ} [NeZero p] {a f g β E R ρ L μ D : ℝ}
    {B : Fin 4 → Return} {V : Set Key} {y : Key → Pair} {T : Key → ℝ}
    {m : MovingMarks β E B V y T} {P : CutAssembly.System a f g β E y T}
    {X : Four m P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {ω : Label → ℝ} {q : Parameter} {τ : ℕ → ℝ}

open Filter
open Stage.Loss (modelGap)

variable {C δ η w : ℝ}

theorem timer_error (hr : Room X ρ L)
    (h : Weights.Old.EdgeBox X (Fin.ofNat 4 M) ρ C) (hC : 0 ≤ C)
    (ha : 1 ≤ a) (hF : 0 < f) (hfg : f < g) (hμ : μ ≤ ρ) (hR : 0 < R)
    (hD : 0 ≤ D) (hd : D/R ≤ δ) (hδ : δ ≤ ρ)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 ρ)
    (hw : ∀ i, |ω i - R*Ω a f g b i| ≤ D)
    (hx : actualQuad a f g ω R M ∈ closedBall 1 ρ)
    {c : Clock Bool p (M+1)} (hτ : c.Centers P b hf τ)
    (e : Fin (M+1)) (i : c.Time e) (he : e.val = M) (hs : c.stamp e i < c.N)
    (hq : q ∈ closedBall (β,E) δ)
    (hg : modelGap μ (c.center M + c.out M) (c.stamp e i) < 1) :
    let n := M+(side i.val).toNat
    |m.period (vertex a f g (Fin.ofNat 4 n)) (q,pairRates ω R a n) / speed a M n -
      τ (c.stamp e i)| ≤ C*δ + C*modelGap μ (c.center M + c.out M) (c.stamp e i) := by
  have he' : c.stamp e i < c.center (e.val+1) := by rw [he]; exact hs
  have hnom := nominal_timer hr (zero_lt_one.trans_le ha) hz hτ e i he'
  have hi := stamp_index c e i
  rw [he] at hnom hi
  have hj := timer_visit h hC hμ (nominal_mem (M := M) hr.positive.le (hz _)) hi hg
  have hk := timer_native h hC ha hF hfg hR hD hd hδ (hz _) hw hx hq (side i.val)
  have ht := physical_duration m P (zero_lt_one.trans_le ha) hF hfg hR ω M (side i.val) q
  dsimp only at ht ⊢
  rw [ht,hnom]
  exact (abs_sub_le _ (nativePeriod m P (Fin.ofNat 4 M) (side i.val)
    (nominalInput a f g β E b M)).duration _).trans (add_le_add hk hj)

def TimerAt (_X : Four m P) (ρ μ w δ η D R : ℝ) : Prop :=
  ∀ {p M : ℕ} [NeZero p] {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {ω : Label → ℝ} {q : Parameter} {τ : ℕ → ℝ} {c : Clock Bool p (M+1)},
    (∀ j, Profile.factors b j ∈ closedBall 1 ρ) →
    (∀ i, |ω i - R*Ω a f g b i| ≤ D) →
    actualQuad a f g ω R M ∈ closedBall 1 ρ →
    c.Centers P b hf τ →
    ∀ (e : Fin (M+1)) (i : c.Time e), e.val = M → c.stamp e i < c.N →
    q ∈ closedBall (β,E) δ →
    modelGap μ (c.center M + c.out M) (c.stamp e i) < η →
    let n := M+(side i.val).toNat
    |m.period (vertex a f g (Fin.ofNat 4 n)) (q,pairRates ω R a n) / speed a M n -
      τ (c.stamp e i)| < w

theorem TimerAt.mark (ht : TimerAt X ρ μ w δ η D R)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 ρ)
    (hw : ∀ i, |ω i - R*Ω a f g b i| ≤ D)
    (hx : actualQuad a f g ω R M ∈ closedBall 1 ρ)
    {c : Clock Bool p (M+1)} (hτ : c.Centers P b hf τ)
    (e : Fin (M+1)) (i : c.Time e) (he : e.val = M) {s : ℕ}
    (hi : c.stamp e i = s) (hs : s < c.N) (hq : q ∈ closedBall (β,E) δ)
    (hg : modelGap μ (c.center M + c.out M) s < η) :
    |m.period (vertex a f g (Fin.ofNat 4 (c.mark s))) (q,pairRates ω R a (c.mark s)) /
      speed a M (c.mark s) - τ s| < w := by
  subst s
  rw [c.mark_stamp e i,he]
  exact ht hz hw hx hτ e i he hs hq hg

theorem timer (hr : Room X ρ L) (ha : 1 ≤ a) (hF : 0 < f) (hfg : f < g)
    (hμ : μ ≤ ρ) (hw : 0 < w) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ δ ≤ ρ ∧ η ≤ 1 ∧
      ∀ D : ℝ, 0 ≤ D → ∀ᶠ R : ℝ in atTop, TimerAt X ρ μ w δ η D R := by
  obtain ⟨C,hC,hbox⟩ := ((eventually_gt_atTop (0:ℝ)).and (Weights.Old.four_boxes hr)).exists
  let δ := min ρ (w/(4*C))
  have hδ : 0 < δ := lt_min hr.positive (by positivity)
  have hρ : δ ≤ ρ := min_le_left _ _
  have hη : δ ≤ 1 := hρ.trans hr.small.le
  have hcost : C*δ + C*δ < w := by
    have hh := (le_div_iff₀ (show 0 < 4*C by positivity)).mp
      (show δ ≤ w/(4*C) from min_le_right _ _)
    linarith only [hw,hh]
  refine ⟨δ,δ,hδ,hδ,hρ,hη,?_⟩
  intro D hD
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (D/δ)] with R hR h
  have hd : D/R ≤ δ := by
    rw [div_le_iff₀ hR,mul_comm]
    exact (div_le_iff₀ hδ).mp h
  intro p M _ b hf ω q τ c hz hω hx hτ e i he hs hq hg
  have hb := timer_error hr (hbox _) hC.le ha hF hfg hμ hR hD hd hρ hz hω hx
    hτ e i he hs hq (hg.trans_le hη)
  exact hb.trans_lt ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hg.le hC.le)).trans_lt hcost)

end Kirchhoff.Unified.Forecast.Native
