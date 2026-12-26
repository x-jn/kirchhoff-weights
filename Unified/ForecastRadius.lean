module

public import Unified.ForecastReserve
public import Unified.ForecastStage

@[expose] public section

/-!
# Using a stricter forecast radius inside a trial region

Changing the stated radius leaves the common prefix and every
candidate unchanged. This also covers the half-radius estimate for
the drift of the spliced parameters.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade (Label)
open Stage

variable {ι : Type*} {b : Scale ι} {P Q : Parameter → Orbit ι}
    {A W B : ℕ} {v : Parameter} {D r V η ν : ℝ} {x : State ι} {ε : ι → ℝ}

theorem Prediction.enlarge (h : Prediction b P Q x A W B v D r V η ε)
    (hr : η ≤ ν) : Prediction b P Q x A W B v D r V ν ε :=
  ⟨⟨h.paths.shared,fun j hj => (h.paths.close j hj).trans hr,
    fun n hn j hj => (h.paths.near n hn j hj).trans hr,
    h.paths.step,h.paths.total⟩,h.pairs,h.cost⟩

theorem Model.enlarge {a R α β E L : ℝ} {U S H : ℕ → ℝ}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {K M : ℕ} {Y : Set Parameter}
    {F G : Parameter → Orbit Label} {t : State Label}
    (h : Model a R α β E D L η U S H ω γ K W M Y F G t)
    (hr : η ≤ ν) : Model a R α β E D L ν U S H ω γ K W M Y F G t :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1.enlarge hr,h.2.2.2.2.1.trans hr,
    h.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hr (delta_pos ..).le),
    h.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right hr h.1.radius)⟩

end Kirchhoff.Unified.Forecast

namespace Kirchhoff.Unified.Stage

theorem TrialBudget.shrink {a μ L ρ C D A V H B J ν η : ℝ}
    (h : TrialBudget a μ L ρ C D A V H B J ν) (hη : 0 < η) (hr : η ≤ ν) :
    TrialBudget a μ L ρ C D A V H B J η :=
  ⟨h.one,h.lipschitz,h.nonneg,h.source,h.parameter,h.drift,h.first,h.ends,
    h.equality,h.positive,hη,hr.trans h.room,hr.trans h.upper⟩

end Kirchhoff.Unified.Stage
