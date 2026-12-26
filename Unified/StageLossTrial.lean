module

public import Unified.StageLossConstants
public import Unified.StageLossRates
public import Unified.StageLossReturns
public import Unified.StagePassiveAppend

@[expose] public section

/-!
# Invariance of the energy interval from the physical arc data

On the old prefix the model is a second stopped orbit. On the new
edge it is the actual periodic charge, with the old traces and with
zero padding on missing coordinates. The input comparison contains
no estimate of either loss difference.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Loss

open Damping.Waits Damping.Arcs Real Cascade Finset
open Damping.Extension (cutDistance)
open Weights.Inverse (TrialBox)
open Cascade.UniformInverse (Layout)

variable {g : Compact} {q : Input} {a R α μ β : ℝ} {V S H : ℕ → ℝ}
    {p : ℕ → ℕ} {K W M N c : ℕ} {F : Finset ℕ}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {ℓ m₀ : ℕ → ℝ}

structure ArcData (g : Compact) (q : Input) (a R α μ β : ℝ)
    (ω : Label → ℝ) (γ : ℝ → ℝ) (V S H : ℕ → ℝ) (p : ℕ → ℕ)
    (K M N c : ℕ) (F : Finset ℕ) (ℓ m₀ : ℕ → ℝ) : Prop where
  earlier : ∀ u < middle S H p M, ∃ b : Old (Stage.radius a R V S H p u),
    ℓ u = b.actual ∧ m₀ u = b.reference ∧
    |lossLip b.H b.T b.m b.ν| ≤ q.L ∧
    b.Trial a R α q.L (weight a R α V S H p K M u) (g.radius a μ) q.J S
  appended : ∀ u ∈ Ico (middle S H p M) N, ∃ b : New M,
    ℓ u = b.actual ∧ m₀ u = b.reference ∧
    b.b = Forecast.physical β (Damping.Waits.freq R a (M/4)) b.b.old ω γ ∧
    (∀ i ∈ b.b.old, introEdge i ≤ M) ∧
    (∀ i ∈ b.J, introEdge i ≤ M ∧ i.1 ∈ F) ∧ b.Sampling g.U g.T α S ∧
    b.Difference (Stage.envelope g.A q.D μ c (weight a R α V S H p K M) u)

theorem ArcData.comparison (h : ArcData g q a R α μ β ω γ V S H p K M N c F ℓ m₀)
    (hf : Parameters β V ω γ M) (ha : a ≤ 6*g.U) (hμ : 0 < μ)
    (hr : Ready a R α V S H K) (hm : Moments a R α q.L S) :
    LossComparison a R α μ g.leading (g.secondary q a μ) g.recent V S H p K M N c F ℓ m₀ := by
  constructor
  · intro u hu
    obtain ⟨b,h₁,h₂,hL,hb⟩ := h.earlier u hu
    rw [h₁,h₂]
    have hz := (hr.weight_pos α p K M u).le
    refine b.compare hz (b.delta_le hr.toSchedule hm hz hb) ?_
    have hJ := q.hJ
    have hE := g.radius_pos hr.apos hμ
    exact (mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ q.J + g.radius a μ + 1)).trans
      (le_max_left ..)
  · intro u hu
    obtain ⟨b,h₁,h₂,hp,hi,ht,hs,hv⟩ := h.appended u hu
    rw [h₁,h₂]
    have hd := b.rates hr hf hp hi (fun i h => (ht i h).1) ha
    have he := (hr.errpos (M/4)).le
    have hw := (hr.weight_pos α p K M u).le
    refine (b.compare hr.rpos hr.apos g.hU he (fun i h => (ht i h).2) (hm.speed _) hd
      (b.speeds hs hd) (b.near hs hd hv)).trans (add_le_add ?_ le_rfl)
    have hD := (le_max_right (q.L * (q.J + g.radius a μ + 1)) (g.multiplier * q.D))
    have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD he) hw
    refine le_trans ?_ (add_le_add (le_refl (g.leading * err V R a (M/4) *
      exp (-μ * (cutDistance c u : ℝ)))) hB)
    unfold Compact.leading Compact.multiplier Stage.envelope
    exact le_of_eq (by ring)

variable {ι : Type} {D : ι → Type} {J : Type} {Y : J → Type}
    {n : ℕ} {m : Layout J (Fin n)} {I : ∀ j, Y j} {b : TrialBox m I D N}
    {losses : b.box → ℕ → ℝ}

theorem energy_box
    (hr : EnergyReady a R α V S H K W (g.secondary q a μ) g.recent)
    (hm : Moments a R α q.L S) (hp : Allowed S H W p)
    (hf : Parameters β V ω γ M) (ha : a ≤ 6*g.U) (hμ : 0 < μ)
    (hM : middle S H p M ≤ N) (hN : N ≤ middle S H p (M+1))
    (hF : ∀ l ∈ F, M/4 ≤ l+K+2)
    (h0 : b.E₀ 0 = b.E) (hstep : ∀ n : Fin N, b.E₀ n.succ = b.E₀ n.castSucc - m₀ n.val)
    (hrad : ∀ n, b.energyRad n = g.radius a μ * weight a R α V S H p K M n.val)
    (hL : ∀ j < N, Continuous fun t => losses t j)
    (hx : ∀ t, ArcData g q a R α μ β ω γ V S H p K M N c F (losses t) m₀) :
    Continuous (fun t => energyUpdate b.E (losses t) N) ∧
    (∀ t, b.EnergyBounds (energyUpdate b.E (losses t) N)) ∧
    (∀ t (n : Fin N), energyUpdate b.E (losses t) N n.succ =
      energyUpdate b.E (losses t) N n.castSucc - losses t n.val) :=
  hr.trial hp hM hN hF g.leading_nonneg hμ h0 hstep hrad hL
    (fun t => (hx t).comparison hf ha hμ hr.toReady hm)

end Kirchhoff.Unified.Stage.Loss
