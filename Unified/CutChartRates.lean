module

public import Unified.ForecastKeys
public import Unified.ForecastPatches
public import Weights.InverseMarks

@[expose] public section

/-!
# Active rates in the selected signed chart

The finite type uses the residue of the edge number. Physical rates
use the full edge number, even when the ideal type has already occurred.
They fit the same active space, with the full displacement divided by
the scale of this edge.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.Factors Cascade.EdgeTypes Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Forecast.Native Select
open Forecast (Parameter)

variable {p : ℕ} [NeZero p] {a f g β E R W : ℝ} {V : Set Key}
    {B : Fin 4 → Return} {y : Key → MarkTemplates.Pair} {T : Key → ℝ}
    {b : Values p} {ω : Label → ℝ}

/-- The observed rates in the active space of the signed type. -/
def chartRates (p : ℕ) [NeZero p] (tag : ℕ → Bool) (ω : Label → ℝ) (R a : ℝ)
    (M : ℕ) : Axis (atIndex p tag M) → ℝ :=
  active (EdgeTypes.phase (atIndex p tag M), (Profile.data (scaled ω R a) M).2)

theorem chartRates_error (ha : 0 < a) (hR : 0 < R)
    (hw : ∀ i, |ω i - R * Ω a f g b i| ≤ W) (tag : ℕ → Bool) (M : ℕ) :
    ‖chartRates p tag ω R a M - EdgeTypes.freq a f g b (atIndex p tag M)‖ ≤
      W / (R * a ^ (M/4)) := by
  have he (e : EdgeData) (h : e = edgeData a f g b M) :
      ‖(show CutAssembly.Rates e.1 from active (e.1,(Profile.data (scaled ω R a) M).2)) -
        active e‖ ≤ W / (R * a ^ (M/4)) := by
    subst e
    exact active_error hR ha hw M
  exact he _ (data_index ha f g b tag M)

theorem chartRates_normalized (ha : 0 < a) (hR : 0 < R)
    (p : ℕ) [NeZero p] (tag : ℕ → Bool) (ω : Label → ℝ) (M : ℕ) (d : Bool)
    (q : Parameter) :
    let k := atIndex p tag M
    normalized a (EdgeTypes.phase k) (pair k) d (q,chartRates p tag ω R a M) =
      (q,pairRates ω R a (M+d.toNat)) := by
  have he (j : Fin 4) (hj : j = Fin.ofNat 4 M) :
      normalized a j (CutAssembly.pair j) d
        (q,active (j,(Profile.data (scaled ω R a) M).2)) =
        (q,pairRates ω R a (M+d.toNat)) := by
    subst j
    -- Auxiliary factor units cancel in the physical reading.
    exact actual_normalized ha zero_lt_one (by norm_num : (1:ℝ) < 2) hR ω M d q
  exact he _ (phase_index p tag M)

theorem movingPoint_chart (ha : 0 < a) (hR : 0 < R)
    (m : MovingMarks β E B V y T) (P : CutAssembly.System a f g β E y T)
    (p : ℕ) [NeZero p] (tag : ℕ → Bool) (ω : Label → ℝ) (M : ℕ) (d : Bool)
    (q : Parameter) :
    let k := atIndex p tag M
    let z := (q,pairRates ω R a (M+d.toNat))
    let h := vertex a f g (Fin.ofNat 4 (M+d.toNat))
    movingPoint m P k d (q,chartRates p tag ω R a M) =
      (z,Modal.Mark.read 0 (Modal.reflectPairs (markSign (signs P) k d) (m.state h z))) := by
  intro k z h
  have hk : anchor a (EdgeTypes.phase k) (pair k) d (centerRates a f g k) = h := by
    rw [centerRates,anchor_key ha]
    unfold k
    rw [phase_index,Forecast.Native.phase_eq]
    rfl
  dsimp only [movingPoint]
  rw [hk,chartRates_normalized ha hR]

end Kirchhoff.Unified.Stage
