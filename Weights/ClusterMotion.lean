module

public import Weights.ClusterFixed
public import Weights.ClusterTiny
public import Weights.ClusterUpdates

@[expose] public section

/-!
# Continuity on the finite trial box

The scalar reserve pays for the energy change on the full tube.
The clock is required to be continuous only there. No compactness of
the space of corrections or of the tube is assumed.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open Set MeasureTheory Cascade Weights.Cluster
open Cascade.Directions (Op)

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
  {D : support M → Param} {r : support M → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  (a : c.PacketSystem D r ν) {H B C : ℝ} {L : ℕ → support M → ℝ}

/-- Extend the reduced matrix by the identity outside this finite support. -/
def matrix (z : c.Path) (κ : ℕ → Packets D r → ℝ) (l : Label) (i : ℕ) : Op :=
  if h : l ∈ support M then
    (c.packetPath z κ).reduced a.elastic a.damping a.time (c.marked a.start) a.θ c.N
      ⟨l,h⟩ i else 1

theorem matrix_det (z : c.Path) (κ : ℕ → Packets D r → ℝ) (l : Label) (i : ℕ) :
    (a.matrix z κ l i).det = 1 := by
  rw [matrix]
  split
  · exact Candidate.reduced_det ..
  change LinearMap.det ((1 : Op).toLinearMap) = 1
  rw [ContinuousLinearMap.toLinearMap_one, map_one]

theorem matrix_slot (z : c.Path) (κ : ℕ → Packets D r → ℝ) (b : c.Slot) :
    a.matrix z κ (c.slotLabel b) = a.transfer z κ b := by
  funext i
  rw [matrix,dite_eq_left (c.slotLabel_mem b)]
  rfl

theorem levels {z : c.Path} {κ : ℕ → Packets D r → ℝ}
    (m : (c.packetPath z κ).Window (ν := ν) (β := a.β) (T := a.T)
      (ρ := a.ρ) (c.marked a.start) c.N H L)
    (hθ : ∀ i ≤ c.N, |a.θ i| = 1)
    (hr : ∀ i < c.N, energyFactor a.β H * (∑ j, tolerance (r j)) ≤ c.margin a.β z i) :
    (c.packetPath z κ).Levels (ν := ν) (β := a.β) (c.marked a.start) a.θ c.N H := by
  refine ⟨fun i hi => by rw [← sq_abs,hθ i hi.le,one_pow],m.energy,?_⟩
  intro i hi g hg
  have he := c.packet_reserve ν a.start a.β z κ hi.le
  have hh : c.energyAt z i ≤ H := m.energy i hi
  have hf : ∀ j, ‖g j‖ ≤ tolerance (r j) := hg
  have hm : 0 ≤ c.margin a.β z i :=
    (mul_nonneg (energyFactor_nonneg _ _)
      (Finset.sum_nonneg fun _ _ => (tolerance_pos _).le)).trans (hr i hi)
  have h0 := he.trans_le ((sub_le_self _ hm).trans hh)
  have hc := (m.profile i hi).tube_energy h0 (m.unit i hi) hf (by
    rw [initialBudget_replaceV _ (m.active i hi)]
    exact m.small i hi)
  linarith only [he,hh,(abs_le.mp hc).2,hr i hi]

variable {X : Type*} [TopologicalSpace X] {z : X → c.Path} {κ : X → ℕ → Packets D r → ℝ}

structure Trials (z : X → c.Path) (κ : X → ℕ → Packets D r → ℝ)
    (L : ℕ → support M → ℝ) (H B C : ℝ) : Prop where
  path : Continuous z
  sign : ∀ i ≤ c.N, |a.θ i| = 1
  frequency : ∀ j, 0 < (D j).1
  ceiling : a.β + H + 1 ≤ B
  scale : ∀ x, (c.packetPath (z x) (κ x)).Scale (ν := ν) (β := a.β) (T := a.T)
    (ρ := a.ρ) (c.marked a.start) a.θ c.N B C
  window : ∀ x, (c.packetPath (z x) (κ x)).Window (ν := ν) (β := a.β) (T := a.T)
    (ρ := a.ρ) (c.marked a.start) c.N H L
  reserve : ∀ x i, i < c.N →
    energyFactor a.β H * (∑ j, tolerance (r j)) ≤ c.margin a.β (z x) i
  clock : ∀ i < c.N, ContinuousOn (fun p : X × Packets D r => κ p.1 i p.2)
    {p | p.2 ∈ Candidate.Tube D r}
  pad : ∀ i, c.N ≤ i → ∀ x g, κ x i g = 0
  duration : ∀ i < c.N, ∀ x, 0 < (c.packetPath (z x) (κ x)).duration
    a.elastic a.damping a.time (c.marked a.start) a.θ i

variable {a}

namespace Trials

theorem inside (q : a.Trials z κ L H B C) (x : X) (i : ℕ) (hi : i ≤ c.N) :
    (c.packetPath (z x) (κ x)).errors a.elastic a.damping a.time (c.marked a.start) a.θ i ∈
    Candidate.Tube D r :=
  (q.scale x).errors_mem a.elastic a.damping a.time
    (a.levels (q.window x) q.sign (q.reserve x)) q.ceiling hi

theorem updates (q : a.Trials z κ L H B C) :
    (∀ i ≤ c.N, Continuous (fun x => (c.packetPath (z x) (κ x)).arrival
      a.elastic a.damping a.time (c.marked a.start) a.θ i)) ∧
    (∀ i < c.N, Continuous (fun x => a.cost (z x) (κ x) i)) ∧
    (∀ j i, Continuous (fun x => (c.packetPath (z x) (κ x)).reduced
      a.elastic a.damping a.time (c.marked a.start) a.θ c.N j i)) ∧
    (∀ j i, Continuous (fun x => (c.packetPath (z x) (κ x)).exponent
      a.elastic a.damping a.time (c.marked a.start) a.θ j i)) := by
  refine Candidate.updates_continuous
    (u := fun x => c.packetPath (z x) (κ x)) a.elastic a.damping a.time
    (c.marked a.start) a.θ (fun _ => {p : X × Packets D r | p.2 ∈ Candidate.Tube D r})
    ?_ ?_ q.clock (fun i hi x => q.inside x i hi.le) q.duration q.pad q.frequency
  · intro i _
    exact continuous_pi fun j => (c.read i j.val).continuous.comp q.path
  intro i _
  exact (c.continuous_energyAt i).comp q.path

theorem response_continuous (q : a.Trials z κ L H B C) {i : ℕ} (hi : i ≤ c.N)
    (l : Label) : Continuous (fun x => a.response (z x) (κ x) i l) := by
  by_cases h : l ∈ support M
  · simp only [response,dite_eq_left h,central]
    exact ((continuous_apply (⟨l,h⟩ : support M)).comp (q.updates.1 i hi)).eval continuous_const
  simp only [response,dite_eq_right h]
  exact continuous_const

theorem report_continuous (q : a.Trials z κ L H B C) :
    Continuous (fun x => c.report (a.response (z x) (κ x))) := by
  refine continuous_pi fun e => continuous_pi fun i => continuous_pi fun j => ?_
  exact q.response_continuous (c.stamp_le e i) (kept p c.tag e.val (side (i.val+1)) j)

theorem matrix_continuous (q : a.Trials z κ L H B C) (l : Label) (i : ℕ) :
    Continuous (fun x => a.matrix (z x) (κ x) l i) := by
  by_cases h : l ∈ support M
  · simp only [matrix,dite_eq_left h]
    exact q.updates.2.2.1 ⟨l,h⟩ i
  simp only [matrix,dite_eq_right h]
  exact continuous_const

theorem transfer_continuous (q : a.Trials z κ L H B C) (b : c.Slot) (i : ℕ) :
    Continuous (fun x => a.transfer (z x) (κ x) b i) :=
  q.updates.2.2.1 ⟨_,c.slotLabel_mem b⟩ i

theorem exponent_continuous (q : a.Trials z κ L H B C) (b : c.Slot) (i : ℕ) :
    Continuous (fun x => a.exponent (z x) (κ x) b i) :=
  q.updates.2.2.2 ⟨_,c.slotLabel_mem b⟩ i

theorem account_continuous (q : a.Trials z κ L H B C) (E : ℝ) :
    Continuous (fun x => energyUpdate E (a.cost (z x) (κ x)) c.N) :=
  continuous_energyUpdate q.updates.2.1 E

end Trials
end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
