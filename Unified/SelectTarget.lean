module

public import Unified.SelectCausal
public import Unified.SelectModel

@[expose] public section

/-!
# Which physical data determine the test at the chosen count?

The retained old pairs, energy and source curve determine the
readings through the flight. Neither a discarded coordinate nor a
choice of the target curve can change any test at this step.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors
open Weights.CutReference Weights.Phase Modal.Mark
open Forecast (Parameter Orbit State oldLabels)

variable {a f g β E R η level : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {τ : Key → ℝ} {P : CutAssembly.System a f g β E y τ}
    {m : MovingMarks β E B V y τ} {X : Four m P} {p K M n : ℕ} [NeZero p] {z : Values p}
    {U U' : Label → ℕ → Op} {w : Label → ℝ} {γ : ℝ → ℝ}
    {A A' : Parameter → Orbit Label} {t t' : State Label} {r : HalfStay.Route}
    {S H : ℕ → ℝ} {e e' : ℕ → ℕ}

theorem readings_agree (a R β : ℝ) (w : Label → ℝ) (γ : ℝ → ℝ)
    (A A' A'' : Parameter → Orbit Label) (ht : t.energy = t'.energy)
    (hz : ∀ i ∈ oldLabels K M, t.z i = t'.z i) {j : ℕ} (hj : j ≤ n) :
    readings a R β w γ K M A A' t n j = readings a R β w γ K M A A'' t' n j := by
  have h : Forecast.retain (oldLabels K M) t = Forecast.retain (oldLabels K M) t' := by
    unfold Forecast.retain
    refine congrArg₂ State.mk ?_ ht
    funext i
    by_cases hi : i ∈ oldLabels K M
    · simp only [ite_eq_left hi,hz i hi]
    simp only [ite_eq_right hi]
  rw [readings,readings,h,Forecast.params,Forecast.params,Forecast.qAt_eq _ _ _ _ hj,
    Forecast.qAt_eq _ _ _ _ hj]

/-- This is an assertion about the test values and count. Bounds on the
incoming half of the full model still require its own target estimates. -/
theorem Selected.same_source
    (h : Selected r S H e K M U (transfers X z w R M (middle S H e M) U
      (readings a R β w γ K M A A' t)) η level n)
    (he : ∀ j < M, e j = e' j) (hf : ∀ j, e' j ≤ width K)
    (hu : ∀ i j, j < middle S H e M → U i j = U' i j)
    (ht : t.energy = t'.energy) (hz : ∀ i ∈ oldLabels K M, t.z i = t'.z i)
    (A'' : Parameter → Orbit Label) :
    Selected r S H e' K M U' (transfers X z w R M (middle S H e' M) U'
      (readings a R β w γ K M A A'' t')) η level n := by
  unfold transfers at h ⊢
  exact h.completion he hf hu (fun _ hj => readings_agree a R β w γ A A' A'' ht hz hj)

end Kirchhoff.Unified.Select
