module

public import Kirchhoff.Slow.MarkedItinerary
public import Kirchhoff.Cascade.CutSelection
public import Kirchhoff.Slow.PassageSigns
public import Kirchhoff.Slow.SignedMarks

@[expose] public section

/-!
# Nominal cut endpoints on the four marked orbits

The endpoint phase is exactly the chosen one on the supported periodic
orbit. The change of time scale at the fourth arrival affects the return
time, with no extra scaling of the phase coordinates.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain.Pattern

open Itinerary Cascade Certificate Certificate.Symbolic Modal Modal.Mark Planar
open Cascade.Factors Cascade.MarkTemplates Filter Set
open scoped Topology

/-- Active frequencies at the fixed detuning, in the actual dimension. -/
def rates (ε : ℝ) (r : Fin 4) : CutAssembly.Rates r :=
  active (Profile.nominal (dilation ε) 1 (18/5) r)

theorem edge_rates (ε : ℝ) (r : Fin 4) :
    Cut.edge r (CutAssembly.pair r) (rates ε r) =
      Profile.nominal (dilation ε) 1 (18/5) r := by
  unfold rates
  rw [← placement_active]
  exact Cut.edge_active (placement r) (placement_inclusion r) ⟨fun _ => 1, rfl⟩

variable {w : AllRows} {ε : ℝ} {x : Fin 4 → ℤ → Plane}

theorem key_rates (hw : Prepared w ε) (r : Fin 4) (d : Bool) :
    key (dilation ε) d (Cut.edge r (CutAssembly.pair r) (rates ε r)) =
      vertexKey ε (phase d r) := by
  rw [edge_rates]
  cases d
  · fin_cases r <;> rfl
  · exact key_nominal (zero_lt_one.trans hw.grows) 1 (18/5) r

namespace Marks

variable (M : Marks w ε x)

theorem near_both (hw : Prepared w ε) (r : Fin 4) (d : Bool) :
    M.V ∈ 𝓝 (key (dilation ε) d (Cut.edge r (CutAssembly.pair r) (rates ε r))) := by
  rw [key_rates hw]
  exact M.near _

/-- One phase is fixed for each vertex, independent of the incident edge. -/
def phaseTime (r : Fin 4) : ℝ := (M.nominal r).2.choose

theorem phaseTime_mem (r : Fin 4) :
    M.phaseTime r ∈ Ico 0 (fullTime (freq ε r) (x r) (hits w ε r)) := by
  rw [← (M.nominal r).1]
  exact (M.nominal r).2.choose_spec.1

theorem phaseTime_eq (r : Fin 4) :
    M.y (vertexKey ε r) =
      reflectPairs (M.e r) (FlightTails.path (freq ε r) (x r 0) (M.phaseTime r)) :=
  (M.nominal r).2.choose_spec.2

theorem state_at_rates (hw : Prepared w ε) (r : Fin 4) (v : Bool → Fin 2 → ℝ) (d : Bool) :
    let i := phase d r
    Cut.markedState (dilation ε) r (CutAssembly.pair r) M.y v d (rates ε r) =
      liftState (inclusion d r)
        (reflectPairs (v d * M.e i) (FlightTails.path (freq ε i) (x i 0) (M.phaseTime i))) := by
  dsimp only
  rw [Cut.markedState, signedState, key_rates hw, M.phaseTime_eq, reflect_mul]

theorem period_at_rates (hw : Prepared w ε) (r : Fin 4) (d : Bool) :
    let i := phase d r
    Cut.markedTime (dilation ε) r (CutAssembly.pair r) M.T d (rates ε r) =
      fullTime (freq ε i) (x i) (hits w ε i) / dilation ε ^ MarkTemplates.offset d r := by
  dsimp only
  rw [Cut.markedTime, MarkTemplates.duration, key_rates hw, (M.nominal _).1]
  rfl

end Marks

/-- The nominal phases already use the successive physical signs of both
switches. Only the final return to the first orbit needs a further sign. -/
def linkSign (w : AllRows) (ε : ℝ) (r : Fin 4) (d : Bool) : Fin 2 → ℝ :=
  if r = 3 ∧ d then Paired.finalReflection w ε else 1

theorem linkSign_sq (w : AllRows) (ε : ℝ) (r : Fin 4) (d : Bool) (i : Fin 2) :
    linkSign w ε r d i ^ 2 = 1 := by
  unfold linkSign
  split
  · exact Paired.finalReflection_sq w ε i
  · simp

theorem linkSign_low (w : AllRows) (ε : ℝ) (r : Fin 4) (d : Bool) :
    linkSign w ε r d 0 = 1 := by
  unfold linkSign
  split
  · exact Paired.finalReflection_low w ε
  · rfl

theorem Vertices.signed_marks (hx : Vertices w ε x) (hw : Prepared w ε)
    (e : Fin 4 → Fin 2 → ℝ) (he : ∀ r j, e r j ^ 2 = 1) :
    ∃ M : Marks w ε x, M.e = e :=
  marks_of_branches e he (hx.signed_marked hw e he)

theorem Vertices.stage_marks (hx : Vertices w ε x) (hw : Prepared w ε) :
    ∃ M : Marks w ε x, M.e = Paired.stageSign w ε :=
  hx.signed_marks hw _ (Paired.stageSign_sq w ε)

/-- The signed two-mode path at the common marked phase. -/
def Marks.physical (M : Marks w ε x) (i : Fin 4) : Pair :=
  reflectPairs (M.e i) (FlightTails.path (freq ε i) (x i 0) (M.phaseTime i))

theorem Marks.physical_eq (M : Marks w ε x) (i : Fin 4) :
    M.physical i = M.y (vertexKey ε i) :=
  (M.phaseTime_eq i).symm

/-- Complete marked period in the clock of a given edge. -/
def localPeriod (w : AllRows) (ε : ℝ) (x : Fin 4 → ℤ → Plane) (r : Fin 4) (d : Bool) :=
  let i := phase d r
  fullTime (freq ε i) (x i) (hits w ε i) / dilation ε ^ MarkTemplates.offset d r

def Marks.localState (M : Marks w ε x) (r : Fin 4) (d : Bool) : State (Fin (modes r)) :=
  liftState (inclusion d r)
    (reflectPairs (linkSign w ε r d) (M.physical (phase d r)))

theorem Marks.localState_eq (M : Marks w ε x) (hw : Prepared w ε) (r : Fin 4) (d : Bool) :
    M.localState r d =
      Cut.markedState (dilation ε) r (CutAssembly.pair r) M.y (linkSign w ε r) d (rates ε r) := by
  rw [M.state_at_rates hw, reflect_mul]
  rfl

theorem Marks.localState_section (M : Marks w ε x) (hw : Prepared w ε) (r : Fin 4) (d : Bool) :
    M.localState r d ∈ sectionSet (1/2000) (1001/2000) (inclusion d r 0) := by
  rw [M.localState_eq hw]
  exact Cut.markedState_section M.section_mem (linkSign_sq w ε r d) (linkSign_low w ε r d)
    (mem_of_mem_nhds (M.near_both hw r d))

theorem Marks.period_positive (M : Marks w ε x) (hw : Prepared w ε) (r : Fin 4) (d : Bool) :
    0 < localPeriod w ε x r d := by
  rw [show localPeriod w ε x r d = _ from (M.period_at_rates hw r d).symm]
  exact duration_pos (zero_lt_one.trans hw.grows) M.pos
    (mem_of_mem_nhds (M.near_both hw r d))

theorem Marks.periodic (M : Marks w ε x) (hw : Prepared w ε) (r : Fin 4) (d : Bool) :
    Function.Periodic (flow (1/2000) (rates ε r) (M.localState r d)) (localPeriod w ε x r d) := by
  rw [M.localState_eq hw, show localPeriod w ε x r d = _ from (M.period_at_rates hw r d).symm]
  exact Cut.markedState_periodic M.returns (linkSign_sq w ε r d)
    (mem_of_mem_nhds (M.near_both hw r d))

open BoundedContinuousFunction

/-- Insert a cut between the two actual signed periodic vertices. The
source and target conditions use physical modal states and the doubled
word durations, without any separate continuation choices. -/
def Marks.nominalEdge (M : Marks w ε x) (hw : Prepared w ε) (r : Fin 4)
    (b : CutAssembly.Branches r) (z : ℤ →ᵇ CutAssembly.Chart r)
    (l u : CutAssembly.Chart r)
    (hn : b.Nominal (Cut.params (1/2000) (1001/2000) (rates ε r)) z l u)
    (hl : start (Cut.params (1/2000) (1001/2000) (rates ε r), l) = M.localState r false)
    (hu : start (b.target (Cut.params (1/2000) (1001/2000) (rates ε r), u)) =
      M.localState r true)
    (hL : b.time 0 (Cut.params (1/2000) (1001/2000) (rates ε r), l) = localPeriod w ε x r false)
    (hR : b.time 2 (Cut.params (1/2000) (1001/2000) (rates ε r), u) = localPeriod w ε x r true) :
    CutAssembly.NominalEdge (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T r :=
  ⟨b, linkSign w ε r, z, l, u, linkSign_sq w ε r, hn,
    hl.trans (M.localState_eq hw r false), hu.trans (M.localState_eq hw r true),
    hL.trans (M.period_at_rates hw r false).symm, hR.trans (M.period_at_rates hw r true).symm⟩

theorem Marks.continue_system (M : Marks w ε x) (hw : Prepared w ε)
    (N : (r : Fin 4) →
      CutAssembly.NominalEdge (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T r) :
    ∃ P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T,
      CutAssembly.Extends P N :=
  CutAssembly.continue_system N (zero_lt_one.trans hw.grows)
    M.near M.continuous M.duration M.section_mem M.returns

end Kirchhoff.Slow.Chain.Pattern
