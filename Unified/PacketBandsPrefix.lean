module

public import Unified.PacketBandsPast
public import Unified.PacketFutureTimes
public import Unified.RestorePast
public import Damping.SpectralCentral

@[expose] public section

/-!
# From any solved packet stage to the physical central prefix

Changing the presentation of the waits affects only the proofs
of the clock bounds. The support and initial modal coordinates stay
definitionally equal to the ones in the solved box.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Weights.Cluster (FrequencyBudget)
open Kirchhoff.Unified.Stage.Restore
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}

open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Kirchhoff.Weights.Cluster (stageWeight)

open Kirchhoff.Weights.Cluster (CentralPrefix passiveFactor totalLossFactor)
open Filter

variable {d : PacketScale s U w} {x : PacketShot d c p M} {e : ℕ → ℕ}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "S₀" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
namespace PacketShot

def align {S H : ℕ → ℝ} {t : ℝ}
    {hs : Stage.Schedule s.a d.R V₁ S H} (a : CentralPrefix M (width K) b.Z⁻¹ t (μ/4) hs
    d.F PacketScale.beta_pos PacketScale.beta_one c.time.le d.inside)
    (hs' : Stage.Schedule s.a d.R V₁ S₀ H₁)
    (hS : S = S₀) (hH : H = H₁) (ht : t = E₁) : CentralPrefix M (width K) b.Z⁻¹ E₁ (μ/4) hs'
    d.F PacketScale.beta_pos PacketScale.beta_one c.time.le d.inside where
  K := a.K
  p := a.p
  low := a.low
  θ := a.θ
  nodes := a.nodes
  allowed := by subst S H; exact a.allowed
  initial := a.initial.trans ht
  agreement := by subst S H; exact a.agreement
  first := by subst S H; exact a.first
  active := by subst S H; exact a.active
  passive := by subst S H; exact a.passive

theorem Valid.allowed (h : x.Valid u B C e) (he : ∀ j, e j ≤ width K) :
    Allowed x.cl.short x.cl.long (width K) x.cl.out := by
  rw [x.short,x.long,← h.outgoing]
  exact Weights.Phase.common_allowed _ _ he

theorem Valid.first (h : x.Valid u B C e) (i : ℕ) (hi : i < M) :
    b.Z⁻¹ ≤ x.g.phaseTime x.path x.κ (x.cl.center i) := by
  have hh : x.cl.center i < x.cl.N := x.cl.strict hi
  obtain ⟨hl,hr⟩ := b.packet_window u.band.chosen h.centers hh c.aperture.radius
  exact (h.trials.window_time h.stops x.t hh hl hr).1

def Valid.prefixAt (h : x.Valid u B C e) (hw : d.AtPlan u B C)
    (he : ∀ j, e j ≤ width K) : CentralPrefix M (width K) b.Z⁻¹ E₁ (μ/4) hw.budget.ready.toSchedule
    d.F PacketScale.beta_pos PacketScale.beta_one c.time.le d.inside :=
  align (d := d) (b := b) (M := M) (K := K) (μ := μ)
    (Clock.prefix_of_trial (F := d.F) (hb := PacketScale.beta_pos)
      (hβ := PacketScale.beta_one) (hT := c.time.le) (hd := d.inside)
      (stop := x.stop) (θ := x.θ) x.schedule (h.allowed he) x.start
      h.anchored h.radius x.t h.agreement h.first)
    hw.budget.ready.toSchedule x.short x.long h.initial

theorem Valid.initial_bound (h : x.Valid u B C e) (hp : x.cl.Prepared μ x.path)
    {i : Label} (hi : i ∈ support M) (h₁ : 1 ≤ i.1) (hF : i ≠ (1,.F)) :
    (x.cl.read 0 i x.path).1^2 + (x.cl.read 0 i x.path).2^2 ≤
      (4 * Real.exp (-μ * s.trialH d.R (i.1-1)))^2 := by
  obtain ⟨l,hl,hli⟩ := x.cl.past_slot hi h₁
  obtain ⟨j,hj⟩ := l.index_surjective (Nat.zero_le x.cl.N) (by simp [hl])
  have hn := hp l hl (hli.symm ▸ hF) j hj
  have hr := x.cl.read_passive h.matches_path l j
  rw [hj,hli] at hr
  rw [hli,x.long,← hr] at hn
  change Arcs.amp (x.cl.read 0 i x.path).1 (x.cl.read 0 i x.path).2 ≤ _ at hn
  have hx := sq_le_sq.mpr (((Arcs.le_amp_fst ..).trans hn).trans (le_abs_self _))
  have hv := sq_le_sq.mpr (((Arcs.le_amp_snd ..).trans hn).trans (le_abs_self _))
  nlinarith only [hx,hv,sq_nonneg (Real.exp (-μ * s.trialH d.R (i.1-1)))]

end PacketShot

theorem PacketScale.AtPlan.central_family (h : d.AtPlan u B C)
    (hs : ∀ M : ℕ, 0 < M → ∃ (e : ℕ → ℕ) (x : PacketShot d c p M),
      (∀ j, e j ≤ width K) ∧ x.Valid u B C e ∧ x.cl.Prepared μ x.path) :
    CentralFamily (width K) b.Z⁻¹ E₁ (μ/4) h.budget.ready.toSchedule
      d.F PacketScale.beta_pos PacketScale.beta_one c.time.le := by
  choose e y he hy hp using fun n : ℕ => hs (4*(n+1)) (by omega)
  refine ⟨d.ω,d.inside,fun n => (hy n).prefixAt h (he n),4,by norm_num,
    μ,u.band.positive,?_⟩
  intro i hi hF
  exact Eventually.of_forall fun n hm => (hy n).initial_bound (hp n) hm hi hF

theorem PacketScale.AtPlan.prefix_family (h : d.AtPlan u B C)
    (hs : ∀ M : ℕ, 0 < M → ∃ (e : ℕ → ℕ) (x : PacketShot d c p M),
      (∀ j, e j ≤ width K) ∧ x.Valid u B C e ∧ x.cl.Prepared μ x.path) :
    PrefixFamily d.F PacketScale.beta_one E₁
      (totalLossFactor c.H c.T (width K) * total s.a d.R V₁ H₁)
      (Join.envelope (passiveFactor c.H c.T) (μ/4) S₀) H₁ := by
  obtain ⟨_,_,v,A,hA,η,hη,hstart⟩ := h.central_family hs
  have hMH : s.A ≤ c.H := (le_self_pow₀ s.cap (by decide : (2:ℕ) ≠ 0)).trans c.limits.upper
  exact h.budget.prefix_family v (inv_pos.mpr ((Real.exp_pos _).trans_le b.large))
    s.cap hMH c.limits.energy.le c.limits.lower h.fieldCap h.timeCap h.frequencyCap
    h.energyCap d.readings.cap d.readings.active hA hη hstart

end Damping.Clusters.Certified

