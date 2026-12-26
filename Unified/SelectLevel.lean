module

public import Unified.SelectKnown
public import Unified.SelectLoss

@[expose] public section

/-!
# Arbitrary test level in the one-edge proposition

The level of the old tests is any number in the prescribed interval.
The prospective loss is computed before the count is selected by
varying only that count. The induction allowance is used for the
matrix estimates regardless of the chosen scalar level.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors
open Weights.CutReference Weights.Coupled Weights.Phase Metric Set Modal.Mark
open Forecast (State)

variable {a f g β E R ρ τ θ μ δ ν α D Z B F W J Y level : ℝ}
    {V : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B₀ V y T} {X : Four m P} {p K M n : ℕ} [NeZero p] {z : Param p}
    {b : Levels} {q : Stage.Passive.Constants}
    {𝒱 S H loss : ℕ → ℝ} {e : ℕ → ℕ} {w : Label → ℝ} {γ : ℝ → ℝ}
    {U : Label → ℕ → Op} {t : State Label}

def Levels.localLoss (b : Levels) (a R α : ℝ) (𝒱 S H : ℕ → ℝ)
    (e : ℕ → ℕ) (K M : ℕ) (Z : ℝ) : ℝ :=
  lossConstant K b.A b.terminal Z * localMaximum a R α 𝒱 S H e K M

local notation "fees" => b.charges a R α 𝒱 S H K Z
local notation "debit" => b.localLoss a R α 𝒱 S H e K M Z

theorem Known.at_level
    (h : Known X K z b θ μ δ ν α D Z R 𝒱 S H B F W J Y q ρ τ γ)
    (hw : ∀ i, |w i - R * Ω a f g (factors z) i| ≤ D)
    (hl : level ∈ Icc b.η (2*b.η)) (hnext : b.η ≤ level - debit)
    (hp : RoutePass (itinerary P (factors z)) S H e U K M level)
    (hu : RegularPath (itinerary P (factors z)) S H e K M U b.C b.q (allowance δ fees M))
    (hin : Forecast.Input q a R α β E Y 𝒱 S H w γ (Weights.Phase.outgoing S H e)
      K (width K) M loss t) :
    let A := Forecast.Native.physical m a f g w R
    let r := itinerary P (factors z)
    let v := readings a R β w γ K M (A M) (A (M+1)) t
    let T := transfers X (factors z) w R M (middle S H e M) U v
    Forecast.Model a R α β E W (J*J) ν 𝒱 S H w γ K (width K) M (closedBall (β,E) ρ)
      (A M) (A (M+1)) t ∧
    ∃ n : ℕ,
      let e' := schedule S H e M n
      Selected r S H e K M U T b.η level n ∧
      RegularPath r S H e' K (M+1) (T n) b.C b.q (allowance δ fees M) ∧
      PreparedBands r S H e' K (M+1) (T n) b.G b.c θ μ ∧
      ∀ U' : Label → ℕ → Op, (∀ i j, (U' i j).det = 1) →
        StepClose a R α 𝒱 S H e' K M (T n) U' Z →
        RegularPath r S H e' K (M+1) U' b.C b.q (allowance δ fees (M+1)) ∧
        RoutePass r S H e' U' K (M+1) (level - debit) ∧
        NewPass K r.H M (scores r S H e' U') (2*b.η) ∧
        PreparedBands r S H e' K (M+1) U' b.G b.c θ μ := by
  intro A r v T
  have hm := h.model hw hin
  have h₀ := h.setup.ready
  have hlim := h₀.half.allowance_bounds M
  have hloc := (h₀.ready.regular e M U (hu.mono hlim.2)).1
  have he : ∀ j, e j ≤ width K := fun j => Nat.le_of_add_le_add_left (hin.allowed j).2
  have h3 : level ≤ 3*b.η := by linarith only [hl.2,h₀.setup.margin]
  have hv := hm.2.2.2.2.1
  obtain ⟨n,hs⟩ := h₀.ready.available hw (fill X w R M (middle S H e M) v)
    he h3 hp hloc hm.2.2.2.1.paths h₀.accepted (hv.trans h₀.accepted)
  have hf := h₀.setup.both.physical h₀.ready.clock.rpos h₀.ready.clock.growth.le
    h₀.displacement (h₀.large.trans h₀.within) hw M
  have hc := h₀.setup.upper.le
  have hcost := h₀.cost.trans hlim.1
  have hr : RegularPath r S H (schedule S H e M n) K (M+1) (T n) b.C b.q
      (allowance δ fees M) :=
    hs.regular hu hc h₀.within ((half_pos h₀.tolerance).le.trans hlim.1)
      ((mul_le_mul_of_nonneg_left (add_le_add le_rfl h₀.large) hc).trans hcost)
      ((mul_le_mul_of_nonneg_left (hv.trans (le_add_of_nonneg_right h₀.predict.le)) hc).trans hcost)
      hf hm.2.2.2.1.paths (transfers_det (b := factors z) (X := X) hu.1)
      (fun _ _ => fill_target (z := factors z))
  obtain ⟨ht,hbands⟩ := h₀.ready.regular _ _ _ (hr.mono hlim.2)
  refine ⟨hm,n,hs,hr,hbands (Pass.weaken hs.pass hl.1),?_⟩
  intro U' hd hstep
  have hreg := hstep.allow (D := fees) (F := b.terminal) h₀.ready.clock hs.bounded
    h₀.setup.localBound h₀.correction rfl hr hd
  obtain ⟨ht',hbands'⟩ := h₀.ready.regular _ _ _ (hreg.mono (h₀.half.allowance_bounds _).2)
  have hclose := hs.local_close h₀.ready.clock h₀.setup.localBound h₀.correction
    h₀.setup.ends ht ht' hstep
  obtain ⟨hpass,hfresh⟩ := hs.stable _ _ hclose
  have h2 : 2*b.η ≤ 3*b.η - debit := by linarith only [hl.2,hnext]
  exact ⟨hreg,hpass,fun i j hj => h2.trans (hfresh i j hj),hbands' (Pass.weaken hpass hnext)⟩

/-- The all-prefix budget dominates each local maximum, even if the
prefix is chosen independently at each stage. The comparison constant
can be any number at least one in the scale choice. -/
theorem Known.levels
    (h : Known X K z b θ μ δ ν α D Z R 𝒱 S H B F W J Y q ρ τ γ) (hZ : 1 ≤ Z)
    (f : ℕ → ℕ → ℕ) (hf : ∀ M j, f M j ≤ width K) :
    let d := fun M => b.localLoss a R α 𝒱 S H (f M) K M Z
    Budgeted b.η d ∧ ∀ M, reserve b.η fees M ∈ Icc b.η (2*b.η) ∧
      b.η ≤ reserve b.η fees (M+1) ∧
      reserve b.η fees (M+1) ≤ reserve b.η fees M - d M := by
  intro d
  have h₀ := h.setup.ready
  have hc : 1 ≤ cost K b.A b.terminal Z :=
    hZ.trans (le_mul_of_one_le_left h₀.correction
      (one_le_pow₀ (le_max_of_le_right (testCost_one K h₀.setup.localBound))))
  have h₁ (M : ℕ) : 0 ≤ d M ∧ d M ≤ fees M := by
    obtain ⟨n,_,he,_⟩ := localMaximum_attained a R α 𝒱 S H (f M) K M
    have hp : 0 ≤ localMaximum a R α 𝒱 S H (f M) K M :=
      (h₀.ready.clock.row_nonneg α _ K M).trans_eq he
    unfold d Levels.localLoss lossConstant
    rw [max_eq_right hc]
    exact ⟨mul_nonneg (zero_le_one.trans hc) hp,mul_le_mul_of_nonneg_left
      (localMaximum_le a R α 𝒱 S H M (hf M)) (zero_le_one.trans hc)⟩
  have h₂ := h₀.ready.loss
  have hs : Summable d :=
    Summable.of_nonneg_of_le (fun M => (h₁ M).1) (fun M => (h₁ M).2) h₂.2.1
  refine ⟨⟨fun M => (h₁ M).1,hs,(hs.tsum_le_tsum (fun M => (h₁ M).2) h₂.2.1).trans h₂.2.2⟩,
    fun M => ⟨h₂.bounds M,(h₂.bounds (M+1)).1,?_⟩⟩
  rw [reserve_succ]
  exact sub_le_sub_left (h₁ M).2 _

end Kirchhoff.Unified.Select
