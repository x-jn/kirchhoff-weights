module

public import Kirchhoff.Slow.VertexReturns
public import Kirchhoff.Slow.PhaseAlignment
public import Kirchhoff.Cascade.CutFrame

@[expose] public section

/-!
# The four endpoint identities in one generation

Marks are chosen on reflected trajectories. Each pair meeting on the
same support uses the same positive crossing. At the last arrival, the
one-hit antiperiod absorbs the low sign, and the change of clock divides
the return time by the common dilation.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain.Pattern

open Modal Modal.Mark Cascade Cascade.MarkTemplates Certificate Certificate.Symbolic
open Filter BoundedContinuousFunction Planar

variable {w : AllRows} {ε : ℝ} {x : Fin 4 → ℤ → Plane}

namespace Marks

variable (M : Marks w ε x)

/-- Both the prescribed orientation and the coordinate frame are retained. -/
def HasEdge (r : Fin 4) : Prop :=
  ∃ N : CutAssembly.NominalEdge (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T r,
    N.v = linkSign w ε r ∧ N.b.frame = CutFrame.frame r

theorem hasEdge (hw : Prepared w ε) (r : Fin 4)
    (b : CutAssembly.Branches r) (z : ℤ →ᵇ CutAssembly.Chart r) (l u : CutAssembly.Chart r)
    (hn : b.Nominal (Cut.params (1/2000) (1001/2000) (rates ε r)) z l u)
    (hl : start (Cut.params (1/2000) (1001/2000) (rates ε r), l) = M.localState r false)
    (hu : start (b.target (Cut.params (1/2000) (1001/2000) (rates ε r), u)) =
      M.localState r true)
    (hL : b.time 0 (Cut.params (1/2000) (1001/2000) (rates ε r), l) =
      localPeriod w ε x r false)
    (hR : b.time 2 (Cut.params (1/2000) (1001/2000) (rates ε r), u) =
      localPeriod w ε x r true)
    (hf : b.frame = CutFrame.frame r) : M.HasEdge r :=
  ⟨M.nominalEdge hw r b z l u hn hl hu hL hR, rfl, hf⟩

theorem stage (he : M.e = Paired.stageSign w ε) (i : Fin 4) :
    M.physical i = reflectPairs (Paired.stageSign w ε i)
      (FlightTails.path (freq ε i) (x i 0) (M.phaseTime i)) := by
  rw [physical, he]

theorem plain (z : Pair) : reflectPairs 1 z = z := by
  ext i <;> simp [reflectPairs]

theorem pair_lift (z : Pair) : liftState (.refl (Fin 2)) z = z :=
  Prod.ext (funext (liftState_fst (.refl _) z)) (funext (liftState_snd (.refl _) z))

theorem localState_left (r : Fin 4) :
    M.localState r false = liftState (inclusion false r) (M.physical (phase false r)) := by
  rw [localState, show linkSign w ε r false = 1 by simp [linkSign], plain]

theorem localState_right (r : Fin 4) (hr : r ≠ 3) :
    M.localState r true = liftState (inclusion true r) (M.physical (phase true r)) := by
  rw [localState, show linkSign w ε r true = 1 by simp [linkSign, hr], plain]

theorem localState_last :
    M.localState 3 true = reflectPairs (Paired.finalReflection w ε) (M.physical 0) :=
  pair_lift _

end Marks

theorem localPeriod_left (w : AllRows) (ε : ℝ) (x : Fin 4 → ℤ → Plane) (r : Fin 4) :
    localPeriod w ε x r false = fullTime (freq ε r) (x r) (hits w ε r) := by
  have ho : MarkTemplates.offset false r = 0 := by fin_cases r <;> rfl
  have hp : phase false r = r := by fin_cases r <;> rfl
  rw [localPeriod, hp, ho, pow_zero, div_one]

theorem localPeriod_right (w : AllRows) (ε : ℝ) (x : Fin 4 → ℤ → Plane)
    (r : Fin 4) (hr : r ≠ 3) :
    localPeriod w ε x r true =
      fullTime (freq ε (phase true r)) (x (phase true r)) (hits w ε (phase true r)) := by
  have ho : MarkTemplates.offset true r = 0 := by fin_cases r <;> first | rfl | contradiction
  rw [localPeriod, ho, pow_zero, div_one]

namespace Paired

variable (D : Paired w ε)

theorem localPeriod_last :
    fullTime (after (dilation ε) .G) (D.point .F .issuer) (high .G).hits =
      localPeriod w ε D.endpoints 3 true := by
  rw [localPeriod, show MarkTemplates.offset true 3 = 1 from rfl, pow_one]
  exact (D.vertices.terminal D.choices).2.1

theorem last_signed (M : Marks w ε D.endpoints) (he : M.e = stageSign w ε) :
    ∃ t, M.localState 3 true = reflectPairs (stageSign w ε 3)
      (FlightTails.path (after (dilation ε) .G) (D.point .F .issuer 0) t) := by
  rw [M.localState_last, M.stage he, show stageSign w ε 0 = 1 from rfl, Marks.plain]
  exact D.align_final (M.phaseTime 0)

theorem planarBase_F (ε : ℝ) :
    Nearby.settings (after (dilation ε) .F) =
      Cut.params (1/2000) (1001/2000) (rates ε 1) := by
  refine Prod.ext rfl ?_
  change pair (dilation ε) (18/5) = ![dilation ε * 1 * 1, (18/5 : ℝ) * 1]
  funext i
  fin_cases i <;> simp [pair]

theorem planarBase_G (ε : ℝ) :
    Nearby.settings (after (dilation ε) .G) =
      Cut.params (1/2000) (1001/2000) (rates ε 3) := by
  refine Prod.ext rfl ?_
  change dilation ε • Physical.frequencies = ![dilation ε * 1 * 1, dilation ε * (18/5) * 1]
  funext i
  fin_cases i <;> simp [Physical.frequencies]

end Paired

end Kirchhoff.Slow.Chain.Pattern
