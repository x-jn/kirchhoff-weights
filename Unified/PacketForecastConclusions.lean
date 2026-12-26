module

public import Unified.PacketForecastModel

@[expose] public section

/-!
# Product and integral information after the no-exit argument

Each subproduct acts on a single fibre throughout, including the
endpoints of the full closed ball. Only the sign of integrated loss
uses the positivity on the graph carrying the probability law.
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

variable {E Z J G η X : ℝ} {W : ℕ} {b : Scale σ r}
    {Q : Set Parameter} {P P' : Parameter → Orbit Label} {t : State σ r}

local notation "VI" => budget β D W a R U H
local notation "out₀" => incoming S H M
local notation "in₀" => incoming S H (M+1)
local notation "A" => inClock a M M P
local notation "A'" => inClock a M (M+1) P'
local notation "δ₀" => err U R a (M/4)
local notation "ε₀" => sizes α S


open Weights.Cluster (dampingRatio)
open Weights.Old (Controlled)
open Cascade.Products (segment)
open Damping.Arcs (rate loss)

variable {n u v : ℕ}

theorem Model.controlled (h : Model a R α β E B D Z η U S H K W M b Q P P' t)
    (hn : n ∈ Icc out₀ (out₀+W)) (hu : u ≤ n+1+in₀) (hv : v ≤ u)
    (hi : i ∈ b.old) (q : Band (σ i) (r i)) :
    Controlled (price D) (segment (fun j => advance (freq b q.val) (dampingRatio q.val)
      (orbitAt (fun x => (A x).period) (fun x => (A' x).period) (params b A A' t n) n j))
      v (u-v)) := by
  refine Packet.controlled h.data h.left h.right h.lipschitz h.product h.short
    h.allowance ?_ ?_ (h.paths.total n hn u hu) hi q hv
  · have := (mem_Icc.mp hn).2
    omega
  · exact fun j hj => h.region _ (h.paths.near n hn j (hj.trans hu))

theorem Model.integrated (h : Model a R α β E B D Z η U S H K W M b Q P P' t)
    (hn : n ∈ Icc out₀ (out₀+W)) (hu : u < n+1+in₀) :
    let p := leg b A A' t n u
    let s := trajectory b A A' t n u
    let F := rate p.active b.d p.v
    let O := passiveRate b p s
    IntervalIntegrable F volume 0 p.duration ∧ IntervalIntegrable O volume 0 p.duration ∧
    IntervalIntegrable (fun t => F t + O t) volume 0 p.duration ∧
    forecastLoss b A A' t n u = loss p.active b.d p.v 0 p.duration +
      ∫ t in (0:ℝ)..p.duration, O t :=
  Packet.integrated (h.regular hn hu.le) b _

theorem Model.pointwise (h : Model a R α β E B D Z η U S H K W M b Q P P' t)
    (hn : n ∈ Icc out₀ (out₀+W)) (hu : u ≤ n+1+in₀)
    (hi : i ∈ oldLabels K M) (q : Band (σ i) (r i)) :
    length ((trajectory b A A' t n u).z i q) ≤ ε₀ i ^ 3 :=
  h.prediction.pairs n hn u hu i (h.old.symm ▸ hi) q

theorem Model.sup (h : Model a R α β E B D Z η U S H K W M b Q P P' t)
    (hn : n ∈ Icc out₀ (out₀+W)) (hu : u ≤ n+1+in₀)
    (hi : i ∈ oldLabels K M) :
    ‖(trajectory b A A' t n u).z i‖ ≤ ε₀ i ^ 3 :=
  h.prediction.sup hn hu (h.old.symm ▸ hi)

end Kirchhoff.Unified.Forecast.Packet
