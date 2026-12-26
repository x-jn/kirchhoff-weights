module

public import Kirchhoff.Gevrey.TraceExtractArcs
public import Kirchhoff.Gevrey.TraceExtractLimit

@[expose] public section

/-!
# Passing the terminal packet lower bound to the timed trajectory

A packet stays fixed while the cutoff tends to infinity, so the finite sum
uses coordinatewise convergence alone. The subsequence is the one already
carrying the clock and the smooth solution.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Filter Duration
open FixedTerminal (Approximation)
open Terminal (packet)
open scoped Topology

variable {β E : ℝ} {H : ℕ → ℝ} {P : Approximation β E}
    {w : P.Trajectory} {φ : ℕ → ℕ}

theorem EndpointConvergence.packet_sum (he : EndpointConvergence P w φ) (j : ℕ) :
    Tendsto (fun N => ∑ n ∈ packet P.slot j,
      (P.X (φ N) (start (P.d (φ N)) (φ N)) n ^ 2 +
      P.V (φ N) (start (P.d (φ N)) (φ N)) n ^ 2))
      atTop (𝓝 (∑ n ∈ packet P.slot j, (w.p n ^ 2 + w.q n ^ 2))) :=
  tendsto_finsetSum (packet P.slot j) (fun n _ => ((he.position n).pow 2).add ((he.velocity n).pow 2))

theorem EndpointConvergence.trace_lower (he : EndpointConvergence P w φ)
    (h : FiniteLower P H) : TraceLower w H := by
  obtain ⟨C, hC, hl⟩ := h
  exact ⟨C, hC, fun j => ge_of_tendsto ((he.packet_sum j).const_mul (Real.exp (C * H j)))
    (he.mono.tendsto_atTop.eventually (hl j))⟩

theorem extract_timed_trace (P : Approximation β E) (h : FiniteLower P H) :
    ∃ (w : P.Trajectory) (d : ℕ → ℝ), Timed w d ∧ TraceLower w H := by
  obtain ⟨w, d, _, ht, he⟩ := extract_timed_convergence P
  exact ⟨w, d, ht, he.trace_lower h⟩

#print axioms extract_timed_trace

end Kirchhoff.Gevrey.Scale
