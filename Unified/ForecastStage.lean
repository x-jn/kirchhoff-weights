module

public import Unified.ForecastUniform
public import Unified.ForecastMarks
public import Unified.ForecastInput
public import Unified.ForecastVelocity

@[expose] public section

/-!
# Model bounds in Step 1 of the extension

The candidate family is a function of the incoming state. The active
reference is still in its original generation clock in the hypotheses.
Rescaling both marks, forming the common prefix and stopping at an
arbitrary integer in the window all take place in the conclusion.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade (Label)
open Stage Damping.Waits Filter
open Damping.Transfer (slowThreshold)

variable {a R α μ β E B F C D J L G η : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ}
    {K M W : ℕ} {q : Passive.Constants} {t : State Label} {ω : Label → ℝ}
    {γ : ℝ → ℝ} {loss : ℕ → ℝ} {P P' : Parameter → Orbit Label}
    {Q : Set Parameter} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

/-- The model is defined on the full integer window. The jump compares
two readings of the same total energy. No loss is paid between them. -/
def Model (a R α β E D L η : ℝ) (U S H : ℕ → ℝ)
    (ω : Label → ℝ) (γ : ℝ → ℝ) (K W M : ℕ) (Q : Set Parameter)
    (P P' : Parameter → Orbit Label) (t : State Label) : Prop :=
  let b := edge a R β ω γ K M
  let r := err U R a (M/4)
  let z := retain (oldLabels K M) t
  let A := inClock a M M P
  let A' := inClock a M (M+1) P'
  let V := budget β D W a R U H
  Data b D r (sizes α S) ∧
  Guide b A Q D r L ∧ Guide b A' Q D r L ∧
  Prediction b A A' z (incoming S H M) W (incoming S H (M+1)) (β,E) D r V η (sizes α S) ∧
  V ≤ η ∧
  ‖view b z - parameter (incomingPassive M) β t‖ ≤ η * delta α S K M ∧
  (∑ i ∈ oldLabels K M, b.ρ i * sizes α S i ^ 4) ≤ η * r

theorem Conditions.predict (hc : Conditions a R α β E B F D (J*L) G q.E η W U S H)
    (hu : Passive.Uniform q a R α μ U S H K W)
    (h : Input q a R α β E G U S H ω γ p K W M loss t)
    (hb : EdgeBox a R β B F C U S H ω γ M)
    (hG : 0 ≤ G) (ha : a ≤ J) (hD : J^2 ≤ D) (hL : 0 ≤ L)
    (hK : B * a⁻¹ ^ K ≤ slowThreshold D)
    (hregion : ∀ x, ‖x - (β,E)‖ ≤ η → x ∈ Q)
    (hp : Marked P Q M J L) (hp' : Marked P' Q (M+1) J L) :
    Model a R α β E D (J*L) η U S H ω γ K W M Q P P' t := by
  obtain ⟨hd,hv⟩ := hc.numerical C ω γ K M hb hK
  have h₁ := hp.guide hb ha hD (Or.inl rfl) K
  have h₂ := hp'.guide hb ha hD (Or.inr rfl) K
  have h₀ := hc.initial K M t h.small (h.energy_estimate hc.time hG)
  have hJ := hc.time.apos.le.trans ha
  have hs := steps_cost hc.time ((Real.exp_pos _).le.trans hc.large) β W M
  refine ⟨hd,h₁,h₂,?_,hc.variation,hc.jump K M t h.small,hv⟩
  refine predictions hd h₁ h₂ (mul_nonneg hJ hL) hc.product hregion h₀ ?_ hs
  intro i hi
  rw [retain_old (show i ∈ oldLabels K M from hi)]
  exact hc.size _ _ (h.magnitude hu hb hi)

/-- For each fixed wait family there is a common large-scale threshold.
The K condition is precisely Width.slow_only. -/
theorem model_size (hf : Family a 𝒰 𝒮 ℋ)
    (hμ : 0 < μ) (hα : α = μ/4) (q : Passive.Constants)
    (hD : Real.exp 1 ≤ D) (hB : 0 ≤ B)
    (hG : 0 ≤ G) (ha : a ≤ J) (hJ : J^2 ≤ D) (hL : 0 ≤ L)
    (hK : B * a⁻¹ ^ K ≤ slowThreshold D) (W : ℕ)
    (hη : 0 < η) (β E F : ℝ) (hregion : ∀ x, ‖x - (β,E)‖ ≤ η → x ∈ Q) :
    ∀ᶠ R : ℝ in atTop, ∀ {C : ℝ} {M : ℕ} {ω : Label → ℝ} {γ : ℝ → ℝ}
      {p : ℕ → ℕ} {loss : ℕ → ℝ} {t : State Label} {P P' : Parameter → Orbit Label},
      Input q a R α β E G (𝒰 R) (𝒮 R) (ℋ R) ω γ p K W M loss t →
      EdgeBox a R β B F C (𝒰 R) (𝒮 R) (ℋ R) ω γ M →
      Marked P Q M J L → Marked P' Q (M+1) J L →
      Model a R α β E D (J*L) η (𝒰 R) (𝒮 R) (ℋ R) ω γ K W M Q P P' t := by
  have hα' : 0 < α := hα.symm ▸ (show 0 < μ/4 by positivity)
  filter_upwards [uniform hf hα' hD hB q.hE hη β E F (J*L) G W,
    hf.passive_ready hμ hα q K W] with R hc hu
  intro C M ω γ p loss t P P' hin hb hp hp'
  exact hc.predict hu hin hb hG ha hJ hL hK hregion hp hp'

end Kirchhoff.Unified.Forecast
