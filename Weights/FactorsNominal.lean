module

public import Weights.FactorsTrace
public import Weights.SlowTests
public import Kirchhoff.Slow.MarkedPassive

@[expose] public section

/-!
# Traces for the actual four marked phases

The missing-frequency inequalities and the extra tests are applied to
the same symbolic pair, continuation, physical phases and periods.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Slow Slow.Chain Slow.Chain.Pattern Cascade Certificate.Symbolic
open Cascade.Factors Cascade.MarkTemplates Filter Topology

variable {w : AllRows} {ε : ℝ} {D : Paired w ε} (M : Marks w ε D.endpoints)
    {P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T}

theorem trace_nominal (r : Fin 4) (d : Bool) (hr : MarkTemplates.offset d r = 0) (ρ : ℝ) :
    markTrace (dilation ε) (1/2000) M.y M.T d
      (Profile.nominal (dilation ε) 1 (18/5) r) ρ =
    |Hill.trace (Hill.profile (1/2000) (Pattern.freq ε (phase d r)) (M.physical (phase d r)))
      (M.T (vertexKey ε (phase d r))) ρ| := by
  have hk := key_rates D.choices r d
  rw [edge_rates] at hk
  have hω := congrArg Prod.snd hk
  change (dilation ε ^ MarkTemplates.offset d r)⁻¹ •
    endpoint d (Profile.nominal (dilation ε) 1 (18/5) r) = (vertexKey ε (phase d r)).2 at hω
  rw [hr, pow_zero, inv_one, one_smul, vertexKey, freq_key] at hω
  have he : (Profile.nominal (dilation ε) 1 (18/5) r).1 = r := rfl
  rw [markTrace, duration, he, hr, pow_zero, div_one, hk, hω, M.physical_eq]
  rfl

theorem trace_external (i : Fin 4) :
    2 < |Hill.trace (Hill.profile (1/2000) (Pattern.freq ε i) (M.physical i))
      (M.T (vertexKey ε i)) (Paired.missing ε i)| := by
  have he : Modal.reflectPairs (fun _ => 1) (M.physical i) = M.physical i := by
    ext <;> simp [Modal.reflectPairs]
  have h := M.physical_trace D i (u := fun _ => 1) (by simp)
  rw [he] at h
  rw [(M.nominal i).1]
  exact h

theorem nominal_traces (h : NominalTests M P) :
    TraceTests (dilation ε) 1 (18/5) (1/2000) M.y M.T (fun _ => 1) := by
  constructor
  · rw [← Profile.nominal, mul_one, mul_one, trace_nominal M 0 false (by decide)]
    exact trace_external M 0
  · rw [← Profile.nominal, mul_one, trace_nominal M 0 true (by decide)]
    exact trace_external M 1
  · rw [← Profile.nominal, mul_one, trace_nominal M 2 false (by decide)]
    exact trace_external M 2
  · rw [← Profile.nominal, mul_one, trace_nominal M 2 true (by decide)]
    exact trace_external M 3
  · rw [← Profile.nominal, mul_one, trace_nominal M 0 false (by decide)]
    exact h.left
  · rw [← Profile.nominal, mul_one, trace_nominal M 0 true (by decide)]
    exact h.right
  · rw [← Profile.nominal, mul_one, trace_nominal M 2 false (by decide)]
    exact h.elliptic

theorem nearby_traces (h : NominalTests M P) :
    ∀ᶠ z in 𝓝 (fun _ => 1), TraceTests (dilation ε) 1 (18/5) (1/2000) M.y M.T z :=
  traceTests_near (zero_lt_one.trans D.choices.grows) M.continuous M.duration M.pos M.near
    (nominal_traces M h)

end Kirchhoff.Weights.Coupled
