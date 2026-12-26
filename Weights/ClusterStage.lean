module

public import Weights.ClusterMotion
public import Weights.ClusterBridge

@[expose] public section

/-!
# Specializing the packet constructions to the signed layout

The scalar box bounds imply the elementary initial estimates for all
passive labels, including the shared marks. The spectral parameters,
weights and real-time unit are then fixed by the chosen schedule.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock

open MeasureTheory Set Cascade Weights.Cluster Damping.Clusters Damping.Clusters.Narrow
open Damping.Waits (ups cutoff)

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
  {b : c.Box} {α H : ℝ}

theorem box_passive (ha : b.Anchored)
    (hrad : ∀ d i, b.rad d i ≤ cutoff α c.short (c.slotLabel d).1)
    (t : b.box) {s : ℕ} (hs : s < c.N) {j : Label} (hj : j ∈ support M)
    (hp : j ∉ activeAt (wholeEdge c.short c.long c.out s)) :
    ‖c.read s j t.val‖ ≤ cutoff α c.short j.1 := by
  obtain ⟨e,i,k,rfl,hik⟩ := c.locate hs
  rw [wholeEdge_eq (c.stamp_mem e i).1 (c.stamp_lt hik)] at hp
  obtain ⟨d,u,_,rfl,hu,_⟩ := c.passive_step hj e i k hik hp
  rw [← hu,c.read_passive (c.matches_box ha t)]
  exact (t.property.2.2.1.1 d u).trans (hrad d u)

theorem energy_ceiling (he : ∀ i, b.E₀ i + b.energyRad i ≤ H) (t : b.box) (s : ℕ) :
    c.energyAt t.val s ≤ H := by
  let i : Fin (c.N+1) := ⟨min s c.N,by omega⟩
  have hu := t.property.2.2.2.1 i
  rw [Real.norm_eq_abs] at hu
  change t.val.2.2 i ≤ H
  linarith only [(abs_le.mp hu).2,he i]

variable {Y V : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 μ} {ω : Y → ℝ} {γ : ℝ → ℝ} {cent d : Label → ℝ}
  {a R m T β B C : ℝ} {k J : ℕ}
  (F : Narrow Label U ω γ cent (fun i => Damping.Waits.freq R a i.1))
  (hb : 0 < β) (hβ : β ≤ 1) (hT : 0 ≤ T)
  (hd : ∀ i, d i ∈ phaseWindow γ (cent i) (Damping.Waits.freq R a i.1))

def stageSystem (c : Clock σ p M) (hN : 0 < c.N) (θ : ℕ → ℝ)
    (hs : Schedule a R (ups γ R a m) c.short c.long) :
    c.PacketSystem (centres β γ d (support M)) (fun j => Damping.Waits.freq R a j.val.1)
      (F.truncatedLaw hβ hd (support M)) where
  start := hN
  β := β
  T := T
  ρ := timeUnit a R c.short c.long c.out
  θ := θ
  elastic := hb.le
  time := hT
  damping := fun i => F.dissipative_truncated hβ hd _ (timeUnit_pos hs c.out i).le

variable {F hb hβ hT hd}
  {stop : b.box → ℕ → Packets (centres β γ d (support M))
    (fun j => Damping.Waits.freq R a j.val.1) → ℝ}
  {θ : ℕ → ℝ}

theorem stage_trials {Δ : ℝ}
    (f : FrequencyBudget a R α m H T B C (ups γ R a m) c.short c.long k J)
    (ho : Allowed c.short c.long J c.out) (hN : 0 < c.N)
    (ha : b.Anchored)
    (hrad : ∀ u i, b.rad u i ≤ cutoff α c.short (c.slotLabel u).1)
    (he : ∀ i, b.E₀ i + b.energyRad i ≤ H)
    (hθ : ∀ i ≤ c.N, |θ i| = 1)
    (hm : 1 ≤ m) (hMH : m ≤ H) (hHβ : 1 ≤ H*β)
    (hB : β + H + 1 ≤ B) (hTB : T ≤ B) (hMC : m + 4 ≤ C) (hHC : 2 * H ≤ C)
    (hcap : ∀ i, F.windows.hi i ≤ m * Damping.Waits.freq R a i.1)
    (hact : ∀ j i, i ∈ activeAt j → F.windows.hi i ≤ m * Damping.Waits.freq R a (j/4))
    (hreserve : ∀ t : b.box, ∀ i < c.N, Δ ≤ c.margin β t.val i)
    (htiny : energyFactor β H *
      (∑ j : support M, tolerance (Damping.Waits.freq R a j.val.1)) ≤ Δ)
    (hclock : ∀ i < c.N, ContinuousOn
      (fun z : b.box × Packets (centres β γ d (support M))
        (fun j => Damping.Waits.freq R a j.val.1) => stop z.1 i z.2)
      {z | z.2 ∈ Candidate.Tube _ _})
    (hpad : ∀ i, c.N ≤ i → ∀ t g, stop t i g = 0)
    (hpos : ∀ i < c.N, ∀ t : b.box, 0 < (c.packetPath t.val (stop t)).duration hb.le
      (fun j => F.dissipative_truncated hβ hd (support M)
        (timeUnit_pos f.ready.toSchedule c.out j).le) hT (c.marked hN) θ i) :
    (c.stageSystem F hb hβ hT hd hN θ f.ready.toSchedule).Trials
      (fun t : b.box => t.val) stop (stageWeight R a c.short c.long c.out (support M)) H B C := by
  refine ⟨continuous_subtypeVal,hθ,?_,hB,?_,?_,fun t i hi => htiny.trans (hreserve t i hi),
    hclock,hpad,hpos⟩
  · exact fun j => zero_lt_one.trans_le (F.reference_bounds hd j.val (hcap j.val)).1
  · intro t
    have h₀ : 0 ≤ c.margin β t.val 0 := (mul_nonneg (energyFactor_nonneg _ _)
      (Finset.sum_nonneg fun _ _ => (tolerance_pos _).le)).trans
        (htiny.trans (hreserve t 0 hN))
    have hh : H ≤ C := by linarith only [hm,hMH,hHC]
    refine stage_scale (ν := F.truncatedLaw hβ hd (support M)) (β := β)
      (w := c.packetPath t.val (stop t)) (low := c.marked hN) (θ := θ)
      (p := c.out) (C := C) f.ready.toSchedule ho f.clock
      (by linarith only [hm,hMH,hb,hB]) hTB ((hm.trans hMH).trans hh) ?_ ?_ ?_ c.N
    · exact fun j => wide f.ready.scale f.ready.growth.le f.width j.val
    · exact fun j => F.parameter_bound hβ hd f.ready hm hMC hcap j.val
    intro j
    exact (Candidate.seed_le (F.truncatedLaw hβ hd (support M))
      (c.packetPath t.val (stop t)) (c.marked hN) (θ := θ) (hm.trans hMH) hHβ
      (by rw [← sq_abs,hθ 0 (Nat.zero_le _),one_pow]) (energy_ceiling he t 0)
      ((c.packet_reserve (F.truncatedLaw hβ hd (support M)) hN β t.val (stop t)
        (Nat.zero_le _)).trans_le (sub_le_self _ h₀)) j).trans hh
  intro t
  exact f.window (F := F) (w := c.packetPath t.val (stop t)) (low := c.marked hN)
    (p := c.out) (N := c.N) hβ hd hm hMH hT hb hHβ hcap hact (fun i _ => energy_ceiling he t i)
    (fun _ hi => c.marked_active hN hi)
    (fun _ hi j hp => box_passive ha hrad t hi j.property hp)

def prefix_of_trial {t₀ : ℝ}
    (hs : Schedule a R (ups γ R a m) c.short c.long)
    (ho : Allowed c.short c.long J c.out) (hN : 0 < c.N)
    (ha : b.Anchored)
    (hrad : ∀ u i, b.rad u i ≤ cutoff α c.short (c.slotLabel u).1)
    (t : b.box)
    (h : (c.packetPath t.val (stop t)).Agreement hb.le
      (fun j => F.dissipative_truncated hβ hd (support M)
        (timeUnit_pos hs c.out j).le) hT (c.marked hN) θ c.N)
    (hfirst : ∀ i < M, t₀ ≤ (c.packetPath t.val (stop t)).duration hb.le
      (fun j => F.dissipative_truncated hβ hd (support M)
        (timeUnit_pos hs c.out j).le) hT (c.marked hN) θ (Damping.Waits.middle c.short c.long c.out i)) :
    CentralPrefix M J t₀ b.E α hs F hb hβ hT hd where
  K := support M
  p := c.out
  low := c.marked hN
  θ := θ
  nodes := c.packetPath t.val (stop t)
  allowed := ho
  initial := by
    change c.energyAt t.val 0 = b.E
    rw [c.energyAt_eq t.val (Nat.zero_le _)]
    exact t.property.2.2.2.2
  agreement := h
  first := hfirst
  active := fun _ hi => c.marked_active hN hi
  passive := fun _ hi j hp => box_passive ha hrad t hi j.property hp

end Kirchhoff.Unified.Stage.Restore.Clock
