module

public import Unified.PacketSampleOld
public import Unified.PacketSampleArc
public import Unified.PacketSamplePassive
public import Damping.SpectralOldTerminal

@[expose] public section

/-!
# The whole retained parameter bound from a signed trial box

No old equation is required beyond the final middle. Its energy is
read from the incoming agreement, and the trial energy uses the first
new flight there.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Weights.Cluster
open Weights.Cluster.Extension (law lift base)
open Damping.Waits (cutoff le_freq)
open Damping.Clusters.Narrow (tolerance_le_cutoff)

variable {σ σ₀ : Type} {p p₀ M k : ℕ} [NeZero p] [NeZero p₀]
    {c : Clock σ p (M+1)} {c₀ : Clock σ₀ p₀ M}
    {b R : ℝ} {D : Label → Param}
    {ν : ∀ i, Measure (Band (D i) (Damping.Waits.freq R b i.1))}
    [∀ i, IsProbabilityMeasure (ν i)]
    {a : c.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1)
      (law ν (support (M+1)))}
    {a₀ : c₀.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1)
      (law ν (support M))}
    {V : ℕ → ℝ} {α P F I H : ℝ}
variable {X X₀ : Type*} [TopologicalSpace X] [TopologicalSpace X₀]
    {f : X → c.Path} {f₀ : X₀ → c₀.Path}
    {l : X → ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1))
      (support (M+1)) → ℝ}
    {l₀ : X₀ → ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1))
      (support M) → ℝ}
    {L : ℕ → support (M+1) → ℝ} {L₀ : ℕ → support M → ℝ}
    {x : X} {x₀ : X₀} {B C B₀ C₀ μ A J E : ℝ}
    {Y : c.State} {Z : c.SideValues} {T : Weights.Inverse.Energy c.N}

set_option maxHeartbeats 600000 in
theorem OldHistory.source_shift
    (h : OldHistory a₀ a α V k P F I (f₀ x₀) (f x) (l₀ x₀) (l x))
    (q₀ : a₀.Trials f₀ l₀ L₀ H B₀ C₀) (q : a.Trials f l L H B C)
    (ha : (c₀.packetPath (f₀ x₀) (l₀ x₀)).Agreement a₀.elastic a₀.damping a₀.time
      (c₀.marked a₀.start) a₀.θ c₀.N)
    (hc : RetainedClock c₀ c) (hβ : a₀.β = a.β)
    (hr : Ready b R α V c.short c.long k) (hm : Loss.Moments b R α 2 c.short)
    (hα : 2*α ≤ R)
    (hR : 4*(4+2*sourceGap I H+2*(2*H)) ≤ R)
    (hsmall : boxFactor b P (Fintype.card Letter) R ≤ 1)
    (hcut : ∀ j, 2 * cutoff α c.short j ^ ((1:ℝ)/4) ≤ 1)
    (hz : c₀.Matches (f₀ x₀)) (hs : c₀.Small α (f₀ x₀))
    (hZ : ∀ d : c.Slot, ∀ u : d.Local c.N, d.index u ≤ c.center M →
      (c.slotLabel d).1 + k + 3 ≤ M/4 →
        Z d u = a₀.pointAt (f₀ x₀) (l₀ x₀) (c.slotLabel d) (d.index u))
    (hT : ∀ u : Fin (c.N+1), u.val ≤ c.center M → T u = c₀.energyAt (f₀ x₀) u.val)
    (t : (c.trial b R α μ A J E V k Y Z T).box) (ht : t.val = f x)
    (e : Fin (M+1)) (he : e.val < M) (i : c.Time e)
    (hq : |(a₀.edgeReading (f₀ x₀) (l₀ x₀) e.val (c.stamp e i)).1| ≤ 2) :
    dist (a₀.edgeReading (f₀ x₀) (l₀ x₀) e.val (c.stamp e i)) (a.sourceParams (f x) (l x) e i) ≤
      c.trialWeight b R α V k (c.stamp e i) * (energyCap b A μ+1) := by
  have hs' := (c.stamp_mem e i).2.trans (c.strict.monotone he)
  have hi : c.stamp e i < c.N := hs'.trans_lt (c.strict (Nat.lt_succ_self M))
  have hi₀ : c.stamp e i ≤ c₀.N := hs'.trans_eq (hc.center le_rfl).symm
  have hH := zero_le_one.trans ((q.window x).profile _ hi).one
  refine h.old_displacement hc hβ hr hm hα hH hR hsmall e he i
    (q₀.terminal_central x₀ ha hi₀) (q.point_size x hi)
    (q₀.inside x₀ _ hi₀) (q.inside x _ hi.le) ?_ ?_ hq
  · intro j hj
    have hv := hc.passive_box (g := a) (κ := l x) hr hcut hz hs hZ t e he i j hj
    rw [ht] at hv
    exact hv
  have hold := ha.node_energy _ hi₀
  rw [Candidate.trajectory_initial,energy_assemble] at hold
  refine (congrArg₂ (fun u v : ℝ => |u-v|) hold (q.section_energy x hi)).trans_le ?_
  let u : Fin (c.N+1) := ⟨_,hi.trans (Nat.lt_succ_self _)⟩
  have hv := t.property.2.2.2.1 u
  change ‖t.val.2.2 u - T u‖ ≤ energyCap b A μ * c.trialWeight b R α V k (c.stamp e i) at hv
  rw [ht,hT _ hs',Real.norm_eq_abs] at hv
  change |c₀.energyAt (f₀ x₀) (c.stamp e i) - c.energyAt (f x) (c.stamp e i)| ≤ _
  rw [abs_sub_comm,c.energyAt_eq (f x) hi.le]
  exact hv

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
