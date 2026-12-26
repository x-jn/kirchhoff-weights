module

public import Unified.SelectChoose
public import Unified.SelectPhysical
public import Unified.SelectIncoming
public import Unified.ForecastStage

@[expose] public section

/-!
# Integer selection on the physical model of the next edge

The only new parameter path used here is the forecast evaluated from
the retained old pairs and the two marked references. The selected
integer and the appended transfers carry the same tolerance as the
previous stage until the nonlinear correction.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors
open Weights.CutReference Weights.Coupled Weights.Phase Metric Set Modal.Mark
open Forecast (Parameter Orbit State)

variable {a f g β E R : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B V y T} {X : Four m P} {p K M n s j : ℕ} [NeZero p]
    {U : Label → ℕ → Op} {v : ℕ → ℕ → Parameter} {w : Label → ℝ} {i : Label}
    {z : Values p}

theorem fill_target :
    fill X w R M s v n i (s+n+1+j) =
      (physical (targetModels X) a f g z w R M i).arc j (v n (n+1+j)) := by
  have he : (((n+1+j:ℕ):ℤ)-n) = (j:ℤ)+1 := by omega
  simp only [fill,suffix,he,Cut.tag_right (show 0 < (j:ℤ)+1 by omega),
    show s+n+1+j-s = n+1+j by omega]
  rfl

def readings (a R β : ℝ) (w : Label → ℝ) (γ : ℝ → ℝ) (K M : ℕ)
    (A A' : Parameter → Orbit Label) (t : State Label) :=
  Forecast.params (Forecast.edge a R β w γ K M)
    (Forecast.inClock a M M A) (Forecast.inClock a M (M+1) A')
    (Forecast.retain (Forecast.oldLabels K M) t)

variable {r : HalfStay.Route} {θ μ δ ν α D Z W L : ℝ} {b : Levels}
    {𝒱 S H : ℕ → ℝ} {e : ℕ → ℕ} {γ : ℝ → ℝ} {Q : Set Parameter}
    {A A' : Parameter → Orbit Label} {t : State Label}

theorem AtScale.model
    (h : AtScale r K (models X) (targetModels X) (β,E) a f g z b θ μ δ ν α D Z R 𝒱 S H)
    (hw : ∀ i, |w i - R * Ω a f g z i| ≤ D)
    (he : ∀ j, e j ≤ width K)
    (hp : RoutePass r S H e U K M (reserve b.η (b.charges a R α 𝒱 S H K Z) M))
    (hu : RegularPath r S H e K M U b.C b.q (allowance δ (b.charges a R α 𝒱 S H K Z) M))
    (hm : Forecast.Model a R α β E W L ν 𝒱 S H w γ K (width K) M Q A A' t) :
    let v := readings a R β w γ K M A A' t
    let T := transfers X z w R M (middle S H e M) U v
    ∃ n : ℕ, Selected r S H e K M U T b.η (reserve b.η (b.charges a R α 𝒱 S H K Z) M) n ∧
      RegularPath r S H (schedule S H e M n) K (M+1) (T n) b.C b.q
        (allowance δ (b.charges a R α 𝒱 S H K Z) M) := by
  intro v T
  have hpred := hm.2.2.2.1
  exact h.choose hw he hp hu hpred.paths le_rfl hm.2.2.2.2.1 (fill X w R M (middle S H e M) v)
    (fun _ => transfers_det (b := z) (X := X) hu.1)
    (fun _ _ _ => fill_target (z := z))

end Kirchhoff.Unified.Select
