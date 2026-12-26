module

public import Unified.Select
public import Unified.SelectScale
public import Weights.PhaseCalendar
public import Unified.ForecastBounds

@[expose] public section

/-!
# Selection at all stages of a fixed waiting family

The frequency displacement is bounded but may have no periodicity.
The parameter tolerance is fixed before choosing a waiting family.
The large-scale threshold is chosen after that family and the
displacement allowance, and before the stage and the old trajectory.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.Factors Cascade.PassiveRoute Weights.Phase Filter
open Forecast (Parameter Window)
open scoped Topology

variable {r : HalfStay.Route} {K p L : ℕ} [NeZero p] {F : Models} {q₀ : Parameter}
    {a f g A C q η b d ξ R D : ℝ} {z : Values p} {S H : ℕ → ℝ}

def Available (r : HalfStay.Route) (K : ℕ) (F : Models) (q₀ : Parameter)
    (a f g : ℝ) (z : Values p) (A η ξ R D : ℝ) (S H : ℕ → ℝ) : Prop :=
  ∀ {w : Label → ℝ}, (∀ i, |w i - R * Ω a f g z i| ≤ D) →
    ∀ {M : ℕ} {e : ℕ → ℕ} {level : ℝ} {U : Label → ℕ → Op}
      (post : ℕ → Label → ℕ → Op) {u : ℕ → Parameter} {v : ℕ → ℕ → Parameter}
      {g₀ V ε : ℝ},
      (∀ j, e j ≤ width K) → level ≤ 3*η →
      RoutePass r S H e U K M level → LocalBounds r S H e K M U A →
      Window (minimum S H M) (width K) (minimum S H (M+1)) q₀ g₀ V ε u v →
      ε ≤ ξ → V ≤ ξ →
      ∃ n : ℕ, Selected r S H e K M U
        (path (middle S H e M) U (physical F a f g z w R M) v post) η level n

theorem Policy.family (h : Policy r K A C q η b L) (hb : 0 < b)
    (hd : 0 < d) (hc : 0 < C)
    (ht : ∀ i m, m ∈ bands K i → OnTemplate F q₀ (datum r a f g z m i) d C q) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ D : ℝ, 0 ≤ D → ∀ (𝒱 𝒮 ℋ : ℝ → ℕ → ℝ),
      Stage.Family a 𝒱 𝒮 ℋ →
      ∀ᶠ R : ℝ in atTop, Available r K F q₀ a f g z A η ξ R D (𝒮 R) (ℋ R) := by
  let ξ := min d (b/(2*C))
  have hξ : 0 < ξ := lt_min hd (by positivity)
  have hsmall : C * (ξ+ξ) ≤ b := by
    rw [← two_mul,← mul_assoc,mul_comm C]
    exact (le_div_iff₀' (by positivity : 0 < 2*C)).mp (min_le_right ..)
  refine ⟨ξ,hξ,?_⟩
  intro D hD 𝒱 𝒮 ℋ hf
  filter_upwards [every_wait_large hf L,eventual_control hf.growth.le hD hd ht,
    eventually_gt_atTop (0:ℝ),eventually_ge_atTop (D/ξ)] with R hn hg hR hr
  have hz : D/R ≤ ξ := (div_le_iff₀ hR).mpr
    (((div_le_iff₀ hξ).mp hr).trans_eq (mul_comm R ξ))
  intro w hw M e level U post u v g₀ V ε he hl hp hb' hwin hε hV
  exact h post he hl hp hb' (hg w hw M) hwin (hε.trans (min_le_left ..)) (hn M)
    ((mul_le_mul_of_nonneg_left (add_le_add hε hz) hc.le).trans hsmall)
    ((mul_le_mul_of_nonneg_left (hV.trans (le_add_of_nonneg_right hξ.le)) hc.le).trans hsmall)

/-- The full orbit prediction, including an old-pair calculation and
the charge of every step, supplies the needed window directly. -/
theorem Available.prediction {ι : Type*}
    (h : Available r K F q₀ a f g z A η ξ R D S H)
    {w : Label → ℝ} (hw : ∀ i, |w i - R * Ω a f g z i| ≤ D)
    {M : ℕ} {e : ℕ → ℕ} {level : ℝ} {U : Label → ℕ → Op}
    (post : ℕ → Label → ℕ → Op)
    {c : Forecast.Scale ι} {P Q : Parameter → Forecast.Orbit ι} {s : Forecast.State ι}
    {B ρ V ε : ℝ} {size : ι → ℝ}
    (he : ∀ j, e j ≤ width K) (hl : level ≤ 3*η)
    (hp : RoutePass r S H e U K M level) (hu : LocalBounds r S H e K M U A)
    (hpred : Forecast.Prediction c P Q s (minimum S H M) (width K) (minimum S H (M+1))
      q₀ B ρ V ε size) (hε : ε ≤ ξ) (hv : V ≤ ξ) :
    ∃ n : ℕ, Selected r S H e K M U
      (path (middle S H e M) U (physical F a f g z w R M)
        (Forecast.params c P Q s) post) η level n :=
  h hw post he hl hp hu hpred.paths hε hv

end Kirchhoff.Unified.Select
