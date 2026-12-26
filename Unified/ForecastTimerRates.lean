module

public import Unified.ForecastTimerNominal

@[expose] public section

/-!
# Comparing the displaced and the nominal native periods

Both periods are read in the clock of their common edge. The rate
error is bounded by D/R even if the active pair changes generation.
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

open Cascade.MarkTemplates (active)
variable {C δ : ℝ}

theorem timer_rate (ha : 1 ≤ a) (hR : 0 < R) (hD : 0 ≤ D)
    (hw : ∀ i, |ω i - R*Ω a f g b i| ≤ D) (M : ℕ) :
    dist (physicalRates ω R a M) (rates a f g (Fin.ofNat 4 M) (Profile.factors b (M/4))) ≤ D/R := by
  have ha' := zero_lt_one.trans_le ha
  have he := congrArg Prod.snd (Profile.edge_eq ha' f g b M)
  have hn : (show CutAssembly.Rates (Fin.ofNat 4 M) from active (edgeData a f g b M)) =
      rates a f g (Fin.ofNat 4 M) (Profile.factors b (M/4)) :=
    congrArg (fun u => (show CutAssembly.Rates (Fin.ofNat 4 M) from active (Fin.ofNat 4 M,u))) he
  rw [dist_eq_norm,← hn]
  have hsmall : D / (R * a^(M/4)) ≤ D/R :=
    div_le_div_of_nonneg_left hD hR (le_mul_of_one_le_right hR.le (one_le_pow₀ ha))
  exact (Select.active_error hR ha' hw M).trans hsmall

theorem nominal_mem (hρ : 0 ≤ ρ) (hz : Profile.factors b (M/4) ∈ closedBall 1 ρ) :
    nominalInput a f g β E b M ∈ inputs a f g β E (Fin.ofNat 4 M) ρ :=
  ⟨((β,E),Profile.factors b (M/4)),⟨mem_closedBall_self hρ,hz⟩,rfl⟩

theorem timer_native (h : Weights.Old.EdgeBox X (Fin.ofNat 4 M) ρ C)
    (hC : 0 ≤ C) (ha : 1 ≤ a) (hf : 0 < f) (hfg : f < g) (hR : 0 < R)
    (hD : 0 ≤ D) (hd : D/R ≤ δ) (hδ : δ ≤ ρ)
    (hz : Profile.factors b (M/4) ∈ closedBall 1 ρ)
    (hw : ∀ i, |ω i - R*Ω a f g b i| ≤ D)
    (hx : actualQuad a f g ω R M ∈ closedBall 1 ρ)
    (hq : q ∈ closedBall (β,E) δ) (d : Bool) :
    |(nativePeriod m P (Fin.ofNat 4 M) d (q,physicalRates ω R a M)).duration -
      (nativePeriod m P (Fin.ofNat 4 M) d (nominalInput a f g β E b M)).duration| ≤ C*δ := by
  have h₀ : 0 ≤ ρ := (dist_nonneg.trans (mem_closedBall.mp hq)).trans hδ
  have hi : (q,physicalRates ω R a M) ∈ inputs a f g β E (Fin.ofNat 4 M) ρ := by
    rw [Select.rates_eq (zero_lt_one.trans_le ha) hf hfg hR]
    exact ⟨(q,actualQuad a f g ω R M),⟨closedBall_subset_closedBall hδ hq,hx⟩,rfl⟩
  exact ((h.regular d).smooth _ hi _ (nominal_mem h₀ hz)).1.trans (mul_le_mul_of_nonneg_left
    (show max (dist q (β,E)) (dist (physicalRates ω R a M)
       (rates a f g (Fin.ofNat 4 M) (Profile.factors b (M/4)))) ≤ δ from
      max_le (mem_closedBall.mp hq) ((timer_rate ha hR hD hw M).trans hd)) hC)

end Kirchhoff.Unified.Forecast.Native
