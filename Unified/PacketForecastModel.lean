module

public import Unified.PacketForecastConditions
public import Unified.PacketForecastPrediction
public import Unified.PacketForecastInitial
public import Unified.PacketForecastScale
public import Unified.PacketForecastGuides
public import Unified.PacketForecastIntegrated

@[expose] public section

/-!
# A complete forecast on the physical packet spaces

The central history and its actual oscillations enter the model
together. All statements use the generation of the source edge as
the common time unit. The incoming and outgoing parameter jump is
treated apart from this within-edge evolution.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Cascade (Label activeAt)
open Stage MeasureTheory Finset
open Weights.Cluster (Param Band spectralParam)
open Damping.Waits (freq_pos freq_mono freq_add err cutoff old_ratio_small)
open Damping.Transfer (slowThreshold slowThreshold_pos slow_of_threshold)

local notation "λ₀" => Damping.Waits.freq

variable {a R β B L C D α : ℝ} {U S H : ℕ → ℝ}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {K M : ℕ} {i : Label}
    {r : Label → ℝ} {σ : Label → Param}


open Damping.Waits (incoming)
open Weights.Cluster (oscillation central)
open Weights.Old (length)

structure Model (a R α β E B D Z η : ℝ) (U S H : ℕ → ℝ) (K W M : ℕ)
    (b : Scale σ r) (Q : Set Parameter) (P P' : Parameter → Orbit Label)
    (t : State σ r) : Prop where
  beta : b.β = β
  old : b.old = oldLabels K M
  clock : b.ρ = (λ₀ R a (M/4))⁻¹
  data : Data b D (err U R a (M/4)) (sizes α S) (envelope a R B M)
  sign : Dissipative b
  left : Guide b (inClock a M M P) Q D (err U R a (M/4)) Z
  right : Guide b (inClock a M (M+1) P') Q D (err U R a (M/4)) Z
  prediction : Prediction b (inClock a M M P) (inClock a M (M+1) P') t
    (incoming S H M) W (incoming S H (M+1)) (β,E) D (err U R a (M/4))
    (budget β D W a R U H) η (sizes α S)
  variation : budget β D W a R U H ≤ η
  short : budget β D W a R U H ≤ 1
  product : Z * budget β D W a R U H ≤ 1
  lipschitz : 0 ≤ Z
  region : ∀ x, ‖x-(β,E)‖ ≤ η → x ∈ Q
  allowance : ((incoming S H M+W+1+incoming S H (M+1):ℕ):ℝ) *
    (drift b.β D * err U R a (M/4)) ≤ budget β D W a R U H

variable {E Z J G η X : ℝ} {W : ℕ} {b : Scale σ r}
    {Q : Set Parameter} {P P' : Parameter → Orbit Label} {t : State σ r}

local notation "VI" => budget β D W a R U H
local notation "out₀" => incoming S H M
local notation "in₀" => incoming S H (M+1)
local notation "A" => inClock a M M P
local notation "A'" => inClock a M (M+1) P'
local notation "δ₀" => err U R a (M/4)
local notation "ε₀" => sizes α S

theorem Model.paths (h : Model a R α β E B D Z η U S H K W M b Q P P' t) :
    Window out₀ W in₀ (β,E) (drift β D * δ₀) VI η (natural b A t) (params b A A' t) := by
  have hz := h.prediction.paths
  rw [h.beta] at hz
  exact hz

theorem Model.regular (h : Model a R α β E B D Z η U S H K W M b Q P P' t)
    {n u : ℕ} (hn : n ∈ Icc out₀ (out₀+W)) (hu : u ≤ n+1+in₀) :
    (leg b A A' t n u).Regular D :=
  h.prediction.leg_regular h.left h.right h.region hn hu

theorem Conditions.predict
    (hc : Conditions a R α β B L D Z (J*X) G η W U S H)
    (hb : Frame b a R β K M ω γ)
    (h : EdgeBox a R β B L C U S H ω γ M)
    (hd : ∀ i ∈ oldLabels K M, ∀ᵐ q ∂b.ν i, 0 ≤ q.val.2)
    (ha : a ≤ J) (hD : J^2 ≤ D) (hX : 0 ≤ X)
    (hK : B * a⁻¹ ^ K ≤ slowThreshold D)
    (hQ : ∀ x, ‖x-(β,E)‖ ≤ η → x ∈ Q)
    (hp : Marked P Q M J X) (hq : Marked P' Q (M+1) J X)
    (he : |t.energy-E| ≤ G * (count W * total a R U H))
    (hz : ∀ i ∈ b.old, length (central t.z i) ≤ 2*Z*√(ε₀ i)*ε₀ i ^ 3)
    (hh : ∀ i ∈ b.old, ‖oscillation t.z i‖ ≤ ε₀ i ^ 4) :
    Model a R α β E B D (J*X) η U S H K W M b Q P P' t := by
  have hdata := edge_data hb h hc.large hK hc.tilt hc.lower hc.upper hc.alpha
    (hc.mass _) (hc.drift _)
  have hsg := hb.dissipative hc.time hd
  have h₁ := marked_guide hb hp h ha hD (Or.inl rfl)
  have h₂ := marked_guide hb hq h ha hD (Or.inr rfl)
  have hJX := mul_nonneg ((zero_le_one.trans h.schedule.growth.le).trans ha) hX
  have hμ : (3 + |b.β|) * ∑ i ∈ b.old, ε₀ i ^ 4 ≤ η/3 := by
    rw [hb.beta]
    have hm := hc.start b.old
    simp only [moment,pow_zero,one_mul,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
      Real.rpow_natCast] at hm
    exact hm
  have hinit := initial_room (he.trans hc.energy) hdata.mass hμ hc.variation
    (fun i hi => ⟨cutoff_pos α S i.1,hdata.cutoff i hi⟩)
    (fun i _ => hc.opening i.1) hz hh
  rw [hb.beta] at hinit
  have hsize (i) (hi : i ∈ b.old) (q : Band (σ i) (r i)) :=
    initial_size (zero_le_one.trans hdata.one) (cutoff_pos α S i.1) (hdata.cutoff i hi)
      (hc.price i.1) (hz i hi) (hh i hi) q
  have hs : ((out₀+W+1+in₀:ℕ):ℝ) * (Forecast.drift b.β D * δ₀) ≤ VI := by
    rw [hb.beta]
    exact steps_cost hc.time (zero_le_one.trans hdata.one) β W M
  have hη : VI ≤ η := by linarith only [hinit,norm_nonneg (view b t - (β,E))]
  exact ⟨hb.beta,hb.old,hb.clock,hdata,hsg,h₁,h₂,
    predictions hdata hsg h₁ h₂ hJX hc.product hc.short hQ hinit hsize hs,
    hη,hc.short,hc.product,hJX,hQ,hs⟩

end Kirchhoff.Unified.Forecast.Packet
