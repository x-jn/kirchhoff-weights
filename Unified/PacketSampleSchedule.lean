module

public import Unified.PacketSampleLocal
public import Unified.PacketSampleRates
public import Unified.PacketSampleDrift
public import Weights.ClusterForecastStart

@[expose] public section

/-!
# Measured periods against the moving signed reference

A single constant works on all edges and all trial points. The true
offset need not be small. Its change during one flight is paid by
one passive frequency moment and the width bounds.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Old
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Set Metric

variable {p M : ℕ} [NeZero p] {a f g β E D δ C T J : ℝ}
    {V : Set Key} {B : Fin 4 → MarkTemplates.Return}
    {y : Key → MarkTemplates.Pair} {L : Key → ℝ} {m : MovingMarks β E B V y L}
    {P : CutAssembly.System a f g β E y L} {Z : Four m P} {b : Values p}
    {Q : Set (ℝ × ℝ)} {cl : Clock Bool p M}

open Kirchhoff.Weights.Inverse
open MeasureTheory Kirchhoff.Weights.Cluster
namespace PacketSample

variable (s : PacketSample cl Z b Q)

open Damping.Arcs (ceiling)
open Damping.Clusters.Narrow (centres)
open Damping.Waits (clock_le_err one_le_freq)

variable {a₀ A R F B₁ C₁ α d ξ : ℝ}
    {ω : Kirchhoff.Cascade.Label → ℝ} {γ : ℝ → ℝ} {r : support M → ℝ}
    {ν : ∀ l, Measure (Band (centres a₀ γ ω (support M) l) (r l))}
    [∀ l, IsProbabilityMeasure (ν l)]
    {sys : cl.PacketSystem (centres a₀ γ ω (support M)) r ν}
    {X : Type*} [TopologicalSpace X] {z : X → cl.Path}
    {κ : X → ℕ → Packets (centres a₀ γ ω (support M)) r → ℝ}
    {L₁ : ℕ → support M → ℝ} {U τ : ℕ → ℝ} {K : ℕ}

set_option maxHeartbeats 520000 in
theorem packet_close (q : sys.Trials z κ L₁ C B₁ C₁)
    (stop : sys.Stops z τ (fun _ => d) (fun _ => ξ) κ)
    (x : X) (hY : s.Y = (z x).1) (hp : s.params = sys.sourceParams (z x) (κ x))
    (hx : cl.Matches (z x)) (hs : cl.Small α (z x))
    (hc : Calibrated Z δ D C sys.T J) (hC : 2 ≤ C)
    (hQ : Q ⊆ closedBall (β,E) δ)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ)
    (hτ : cl.Centers P b s.frame τ)
    (hJ : ∀ q ∈ Q, J * dist q (β,E) ≤ d)
    (hθ : sys.θ = fun _ => 1)
    (hρ : sys.ρ = timeUnit a R cl.short cl.long cl.out)
    (hω : ∀ l, |ω l - R * Ω a f g b l| ≤ 1)
    (hw : Ready a R α U cl.short cl.long K)
    (hf : Damping.Sparse.FrequencyBox a R a₀ A F C ω γ U cl.short cl.long)
    (hα : α ≤ R) (hm : Loss.Moments a R α 2 cl.short)
    (hr : ∀ l : support M, r l = Damping.Waits.freq R a l.val.1) :
    s.PacketClose R
      (alignmentPrice (ceiling C) sys.T ξ * samplePrice (ceiling C) (2*δ) *
        max 1 (driftPrice (ceiling C) sys.T A)) U (sys.phasePeriod (z x) (κ x)) := by
  intro e i k hk
  let j := cl.stamp e i
  have hi := cl.source_lt e hk
  have hj : 0 < sys.ρ j := (q.scale x).unit _ hi
  have hu : |sys.ρ j| ≤ 1 := by
    rw [abs_of_pos hj,hρ,timeUnit]
    exact inv_le_one_of_one_le₀ (one_le_freq hw.scale hw.growth.le _)
  have ht : sys.ρ j ≤ Kirchhoff.Unified.Stage.radius a R U cl.short cl.long cl.out j := by
    rw [hρ]
    exact clock_le_err hw.rpos hw.growth hw.one _
  have hrate := fun l hl => sys.sample_bounds hρ hf hω e hk (l := l) hl
  have hh := q.face stop x e hk hC hu (fun l hl => (hrate l hl).1)
    (fun l hl => (hrate l hl).2.1)
  let W := Kirchhoff.Unified.Stage.radius a R U cl.short cl.long cl.out j
  let L := driftPrice (ceiling C) sys.T A
  let ε := max 1 L * (s.gap e i + W)
  have hW : 0 ≤ W := hj.le.trans ht
  have hg : 0 ≤ s.gap e i := norm_nonneg _
  have hsum : s.gap e i + W ≤ ε :=
    le_mul_of_one_le_left (add_nonneg hg hW) (le_max_left ..)
  have he : W ≤ ε := (le_add_of_nonneg_left hg).trans hsum
  have hv := (q.start_mark x hi).2
  rw [hθ,one_mul] at hv
  have hd := q.sample_edge_drift x hx hs hw hf hα hm hr e i hi ((le_abs_self _).trans hu)
  dsimp only
  simp only [mul_assoc]
  have ht' := s.close_at sys (z x) (κ x) hc hw.apos hQ hz hτ hJ hY hp hx e hk hh hv
    ((le_add_of_nonneg_right hW).trans hsum)
    (fun l hl => (hrate l hl).2.2.1.trans he) (fun l hl => (hrate l hl).2.2.2.trans he)
    (fun t h => (hd t h).trans (mul_le_mul (le_max_right _ _)
      (ht.trans (le_add_of_nonneg_left hg)) hj.le (zero_le_one.trans (le_max_left _ _))))
  exact ht'

end PacketSample
end Damping.Transfer.Modal
