module

public import Unified.TrialCertified
public import Unified.PacketInverseSystem
public import Unified.PacketArcReturn
public import Unified.PacketArcLift
public import Unified.PacketSampleFlux
public import Damping.SpectralOldRate

@[expose] public section

/-!
# Extra active estimates at the choice of the trial radii

The old comparison here varies the packet data with the central active
input held fixed. Its initial chart gap is zero. Thus its cost does
not depend on the active radius J selected from the inverse budget.
Once J has been fixed, the mixed estimates use the smaller chart
radius selected before the parameter neighbourhood.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Bootstrap Restore Metric
open Arc.StoppedSignal Filter
open Damping.Arcs (ceiling packetEntry)
open Weights.Cluster (oldRate driftPrice)
open scoped Topology

variable {p : ℕ} [NeZero p]
    {a f g β E δ D₀ μ H T d ξ K₀ ψ η J : ℝ}
    {R A ν D C L Λ κₜ H₀ B₀ κ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}

def packetOld (a μ A H T δ ξ H₀ : ℝ) :=
  outputFactor (ceiling H) T * oldRate (1/2000) H T (δ/2) A ξ (energyCap a H₀ μ) 0

def packetNew (A H T ξ : ℝ) :=
  outputFactor (ceiling H) T * (alignFactor (ceiling H) T ξ *
    max 1 (driftPrice (ceiling H) T A))

def packetTolerance (δ ψ : ℝ) :=
  packetEntry (1/2000) (1001/2000) δ * (3*ψ)

structure PacketPrecision (H T δ ξ ψ ε : ℝ) : Prop where
  unit : 3*ψ ≤ 1
  sign : ψ ≤ δ/2
  root : ((1/2000 : ℝ) + 1001/2000 + 3) * (3*ψ) ≤ δ^2/2
  absorb : signalSize (ceiling H) T * packetTolerance δ ψ ≤ 1/2
  stop : signalLimit (ceiling H) T ξ * packetTolerance δ ψ ≤ ξ/2
  mixed : signalRate (ceiling H) T ξ * packetTolerance δ ψ *
    packetEntry (1/2000) (1001/2000) δ ≤ ε
  exterior : operatorFactor (ceiling H) T *
    (alignFactor (ceiling H) T ξ * packetTolerance δ ψ) ≤ ε

structure Radii.PacketFits (r : Radii) (a μ A H T δ ξ ψ H₀ J : ℝ) : Prop where
  old : packetOld a μ A H T δ ξ H₀ ≤ r.B₁
  new : packetNew A H T ξ ≤ r.B₁
  precision : PacketPrecision H T δ ξ ψ (reserve r.ρ r.H₂ J)

theorem packet_precision_small (H T : ℝ) {ε : ℝ} (hd : 0 < δ) (hξ : 0 < ξ) (he : 0 < ε) :
    ∀ᶠ ψ in 𝓝 (0:ℝ), PacketPrecision H T δ ξ ψ ε := by
  have small (f : ℝ → ℝ) (hf : Continuous f) (h : f 0 = 0) {z : ℝ} (hz : 0 < z) :
      ∀ᶠ ψ in 𝓝 (0:ℝ), f ψ ≤ z :=
    hf.continuousAt.eventually (ge_mem_nhds (h.trans_lt hz))
  have hs (k : ℝ) {z : ℝ} (hz : 0 < z) :
      ∀ᶠ ψ in 𝓝 (0:ℝ), k * packetTolerance δ ψ ≤ z :=
    small _ (by unfold packetTolerance; fun_prop) (by simp [packetTolerance]) hz
  have hm := small (fun ψ => signalRate (ceiling H) T ξ * packetTolerance δ ψ *
      packetEntry (1/2000) (1001/2000) δ)
    (by unfold packetTolerance; fun_prop) (by simp [packetTolerance]) he
  have hx := small (fun ψ => operatorFactor (ceiling H) T *
      (alignFactor (ceiling H) T ξ * packetTolerance δ ψ))
    (by unfold packetTolerance; fun_prop) (by simp [packetTolerance]) he
  filter_upwards [small (fun ψ => 3*ψ) (by fun_prop) (by simp) zero_lt_one,
    ge_mem_nhds (half_pos hd),
    small (fun ψ => ((1/2000 : ℝ) + 1001/2000 + 3) * (3*ψ))
      (by fun_prop) (by simp) (half_pos (pow_pos hd 2)),
    hs (signalSize (ceiling H) T) (half_pos zero_lt_one),
    hs (signalLimit (ceiling H) T ξ) (half_pos hξ),hm,hx] with ψ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

private theorem packet_radii_core
    (hg : 1 < a) (hr : Room X η L) (hμ : 0 < μ) (hsmall : μ ≤ η)
    (hf : ∀ u, (P u).b.frame = CutFrame.frame u) (hs : ∀ u d, signs P u d 0 = 1)
    (hb : ∀ n, Profile.factors b n ∈ closedBall (1 : Profile.Quad) η)
    (hc : CutAssembly.selectedFamily P B δ D₀ μ b hf)
    (hi : SignedEstimate P B b hf μ)
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hβ : β < H) (hE : 0 ≤ E) (hEH : E < H)
    (hδ : 0 < δ) (hξ : 0 < ξ) (hd : 0 < d) (hK : 1 ≤ K₀)
    (D₁ κ₁ : ℝ) (hκ₁ : 0 < κ₁) :
    ∃ D : ℝ, 1 ≤ D ∧ D₁ ≤ D ∧ ∃ κ : ℝ, 0 < κ ∧ κ ≤ κ₁ ∧ ∀ H₀ ≥ 0, ∀ Λ ≥ 0, ∃ J > (0:ℝ),
      ∀ᶠ ψ in 𝓝[>] (0:ℝ), 0 < ψ ∧ ∀ᶠ ν in 𝓝[>] (0:ℝ), ν ≤ η ∧
        ∃ r : Radii, r.Fits P b hf μ L δ H T d ξ K₀ ψ D H₀ Λ J ν ∧
          r.PacketFits a μ A H T δ ξ ψ H₀ J ∧
          ∀ (q : Passive.Constants), q.J = J → ∀ (K W : ℕ), ∀ κₜ > 0,
          ∀ {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}, Family a 𝒰 𝒮 ℋ →
          (∀ᶠ R : ℝ in atTop, ∀ j, 𝒮 R (j+1) ≤ 2*𝒮 R j) →
          ∀ᶠ R : ℝ in atTop,
            r.Works X b hf R μ A T ν D L Λ κₜ H₀ κ ψ q K W (𝒰 R) (𝒮 R) (ℋ R) := by
  obtain ⟨B₀,hB₀,ρ,hρ,hsrc,ψ₀,hψ₀,harc⟩ :=
    Clock.uniform_arcs hc hβ hE hEH hδ hξ hd hδ hK T
  obtain ⟨D,hD,hD₁,ρ₁,H₂,κ,C,hκ₀,hρ₁,hκ,hC,hdom,hset⟩ :=
    packet_trial_system hg hr hμ hsmall hf hs hb hc hi hA hT (zero_le_one.trans hB₀) D₁ κ₁ hκ₁
  refine ⟨D,hD,hD₁,κ,hκ,hκ₀,?_⟩
  intro H₀ h₀ Λ hΛ
  obtain ⟨B₁,⟨⟨hJ,hsys⟩,hB,hm⟩,hold,hnew⟩ :=
    (((hset H₀ h₀ Λ hΛ).and ((eventually_ge_atTop B₀).and
      (eventually_ge_atTop (Arc.moveCost H T δ ξ * (energyCap a H₀ μ + 1))))).and
      ((eventually_ge_atTop (packetOld a μ A H T δ ξ H₀)).and
        (eventually_ge_atTop (packetNew A H T ξ)))).exists
  let J := activeRadius C H₂ B₁
  have ho : 1 ≤ H₂ := hsys.exists.choose_spec.2.1.one
  have hres : 0 < reserve ρ₁ H₂ J := reserve_pos hρ₁ ho hJ
  refine ⟨J,hJ,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (ge_mem_nhds hψ₀).filter_mono nhdsWithin_le_nhds,
    (Arc.precision_small β E H T δ ξ B₀ hres).filter_mono nhdsWithin_le_nhds,
    (packet_precision_small H T hδ hξ hres).filter_mono nhdsWithin_le_nhds]
      with ψ hψ hψ' hprec hpack
  refine ⟨hψ,?_⟩
  obtain ⟨hu,hsource⟩ := harc ψ ⟨hψ,hψ'⟩
  filter_upwards [hsys,launch_scales hμ hψ hr.bound.le a] with ν hn hl
  let r : Radii := ⟨ρ₁,H₂,C,B₀,B₁,ρ⟩
  refine ⟨hn.1,r,⟨hC,hρ₁,hn.2.1,hB,hm,hdom,hsrc,hu,hsource,hprec⟩,⟨hold,hnew,hpack⟩,?_⟩
  intro q hj K W κₜ hκₜ 𝒰 𝒮 ℋ h hS
  have hbudget : TrialBudget a μ L ρ₁ C D H₀ Λ H₂ B₁ q.J ν := by
    rw [hj]
    exact hn.2.1
  filter_upwards [hn.2.2 q K W κₜ hκₜ h hS,hl D H₀ q.J h,hbudget.early hρ₁ h hμ,
    h.angles (show 0 < μ/4 by positivity) K W (q.C*q.F) q.B q.c
      (Weights.Phase.boundaryCost q.B q.c μ (μ/4) (q.C*q.F)) zero_lt_one]
    with R hd hl he ha
  exact ⟨hd,hl,he,ha⟩

end Kirchhoff.Unified.Stage

namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Certificate (allRows)
open Kirchhoff.Slow.Chain.Pattern (linkSign_low)
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.CutReference
open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Filter Metric
open scoped Topology

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {μ : ℝ} {p K : ℕ} [NeZero p] {z : Param p}

variable {H T d v K₀ : ℝ}

set_option maxRecDepth 4096 in
theorem Selected.packet_radii (h : s.Selected μ K z) (hμ : 0 < μ) (hu : μ ≤ s.δ)
    (ht : 0 < T) (hH : 1 < H) (hd : 0 < d) (hv : 0 < v) (hK : 1 ≤ K₀)
    (D₁ κ₁ : ℝ) (hκ₁ : 0 < κ₁) :
    ∃ D : ℝ, 1 ≤ D ∧ D₁ ≤ D ∧ ∃ κ : ℝ, 0 < κ ∧ κ ≤ κ₁ ∧ ∀ H₀ ≥ 0, ∀ Λ ≥ 0, ∃ J > (0:ℝ),
      ∀ᶠ ψ in 𝓝[>] (0:ℝ), 0 < ψ ∧ ∀ᶠ ν in 𝓝[>] (0:ℝ), ν ≤ s.δ ∧
        ∃ r : Radii, r.Fits s.P (factors z) s.frame μ s.J s.d H T d v K₀ ψ D H₀ Λ J ν ∧
          r.PacketFits s.a μ s.A H T s.d v ψ H₀ J ∧
          ∀ (q : Passive.Constants), q.J = J → ∀ κₜ > 0,
          ∀ᶠ R : ℝ in atTop, r.Works s.X (factors z) s.frame R μ s.A T ν D s.J Λ
            κₜ H₀ κ ψ q K (Weights.Phase.width K) (s.trialU R) (s.trialS R) (s.trialH R) := by
  have hr := s.room.toSectionRoom.toJointRoom.toRoom
  have hb := h.factor_inside
  obtain ⟨_,_,_,hc,hi,_⟩ := h
  obtain ⟨D,hD,hD₁,κ,hκ,hκ₀,hc'⟩ :=
    packet_radii_core s.grows hr hμ hu s.frame s.low_sign hb hc hi
      (zero_le_one.trans s.cap) ht.le (lt_trans (by norm_num) hH)
      (by norm_num) (lt_trans (by norm_num) hH) s.cuts.pos hv hd hK D₁ κ₁ hκ₁
  refine ⟨D,hD,hD₁,κ,hκ,hκ₀,?_⟩
  intro H₀ h₀ Λ hΛ
  obtain ⟨J,hJ,hh⟩ := hc' H₀ h₀ Λ hΛ
  refine ⟨J,hJ,?_⟩
  filter_upwards [hh] with ψ hψ
  refine ⟨hψ.1,?_⟩
  filter_upwards [hψ.2] with ν hν
  obtain ⟨hle,r,hfits,hpack,hw⟩ := hν
  exact ⟨hle,r,hfits,hpack,fun q he κₜ hk =>
    hw q he K (Weights.Phase.width K) κₜ hk s.trial_family s.trial_double⟩

end Damping.Clusters.Certified

