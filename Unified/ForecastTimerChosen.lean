module

public import Unified.ForecastTimer
public import Unified.StageNewInput

@[expose] public section

/-!
# The duration estimate on a selected family

The nominal factors may be chosen in the inner half of the common
box. Every bounded displacement is admitted at all sufficiently large
scales, uniformly over all subsequent lengths and extra waits. This
specialization uses the mark prescribed at the observation node.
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

open Weights.Coupled (piecesOf Chosen Param factors)
open Filter
open Stage.Loss (modelGap)
variable {s K : ℕ} {lo hi w δ η : ℝ} {z : Param p}

theorem TimerAt.restrict (ht : TimerAt X ρ μ w δ η D R)
    {w' δ' η' D' : ℝ} (hw : w ≤ w') (hδ : δ' ≤ δ) (hη : η' ≤ η) (hD : D' ≤ D) :
    TimerAt X ρ μ w' δ' η' D' R := by
  intro p M _ b hf ω q τ c hz hω hx hτ e i he hs hq hg
  exact (ht hz (fun j => (hω j).trans hD) hx hτ e i he hs
    (closedBall_subset_closedBall hδ hq) (hg.trans_le hη)).trans_le hw

theorem TimerAt.edge (ht : TimerAt X ρ μ w δ η D R)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 ρ)
    (hw : ∀ i, |ω i - R*Ω a f g b i| ≤ D)
    (hx : actualQuad a f g ω R M ∈ closedBall 1 ρ)
    {c : Clock Bool p (M+1)} (hτ : c.Centers P b hf τ)
    (hs : s ∈ Finset.Ico (c.center M) c.N) {n : ℕ} (hn : c.mark s = n)
    (hq : q ∈ closedBall (β,E) δ)
    (hg : modelGap μ (c.center M + c.out M) s < η) :
    |m.period (vertex a f g (Fin.ofNat 4 n)) (q,pairRates ω R a n) /
      speed a M n - τ s| < w := by
  obtain ⟨e,i,he,hi⟩ := Stage.Restore.Clock.at_last hs
  rw [← hn]
  exact ht.mark hz hw hx hτ e i he hi (Finset.mem_Ico.mp hs).2 hq hg

theorem timer_chosen (hr : Room X ρ L) (hμ : μ ≤ ρ) (hw : 0 < w)
    (hz : Chosen (piecesOf P) a f g lo hi K z)
    (hi₀ : Icc lo hi ⊆ closedBall 1 (ρ/2)) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ δ ≤ ρ ∧ η ≤ 1 ∧
      ∀ D : ℝ, 0 ≤ D → ∀ᶠ R : ℝ in atTop,
      ∀ {ω : Label → ℝ}, (∀ i, |ω i - R*Ω a f g (factors z) i| ≤ D) →
      ∀ {M : ℕ} {c : Clock Bool p (M+1)} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
        {τ : ℕ → ℝ}, c.Centers P (factors z) hf τ →
      ∀ {s : ℕ}, s ∈ Finset.Ico (c.center M) c.N →
      ∀ {n : ℕ}, c.mark s = n →
      ∀ {q : Parameter}, q ∈ closedBall (β,E) δ →
      modelGap μ (c.center M + c.out M) s < η →
      |m.period (vertex a f g (Fin.ofNat 4 n)) (q,pairRates ω R a n) /
        speed a M n - τ s| < w := by
  obtain ⟨δ,η,hδ,hη,hd,he,ht⟩ := timer hr hz.grows.le hz.lower hz.ordered hμ hw
  have hb := Select.factor_ball hr.positive.le hz.box_mem
    (hi₀.trans (closedBall_subset_closedBall (half_le_self hr.positive.le)))
  refine ⟨δ,η,hδ,hη,hd,he,?_⟩
  intro D hD
  filter_upwards [ht D hD,Select.actual_quad (D := D) hz hr.positive hi₀]
    with R hR hq ω hω M c hf τ hτ s hs n hn q hmem hg
  exact hR.edge hb hω (hq ω hω M) hτ hs hn hmem hg

end Kirchhoff.Unified.Forecast.Native
