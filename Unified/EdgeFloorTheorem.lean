module

public import Unified.EdgeFloorArbitrary
public import Unified.EdgeFloorEscape
public import Unified.WaitTheorem
public import Damping.TerminalFamilyWeighted

@[expose] public section

/-!
# The closed-edge lower bound for the full construction

All thresholds are chosen after the family of waits. The resulting
solution has one clock for all return and flight nodes and the same
frequencies on every edge. The physical field is the rescaling of the
trajectory in the active mass estimate.
-/

noncomputable section
namespace Kirchhoff.Threshold

open Cascade Cascade.Factors Weights Weights.Coupled Weights.Phase Unified
open Damping.Clusters Damping.Terminal Filter
open Stage.Restore (profileConstant profileConstant_pos)

local notation "β₀" => (1/2000 : ℝ)
local notation "E₀" => (1001/2000 : ℝ)

/-- The geometric parameters are independent of both damping and waits.
The estimates use the entire active set determined by the individual
edge, including the initial edge and both readings of every switch. -/
theorem fixed_family_edges :
    ∃ a L U A μ : ℝ, 1 < a ∧ a < 2 ∧ 0 < L ∧ L < U ∧ 2 + a * U ≤ A ∧ 0 < μ ∧
      ∀ ϑ : ℝ, ϑ < 1 → ∃ (Ω₀ : Label → ℝ) (d T D : ℝ) (W : ℕ),
      (∀ i, L * a^i.1 ≤ Ω₀ i ∧ Ω₀ i ≤ U * a^i.1) ∧ 0 < d ∧ 0 < T ∧ 0 < D ∧
      ∀ (g : ℝ → ℝ) (V S H : ℝ → ℕ → ℝ), Stage.WaitFamily a A ϑ g V S H →
      ∀ᶠ R : ℝ in atTop, ∃ (e : Label ↪ ℕ) (out : ℕ → ℕ) (Q : Approximation β₀ E₀ g)
        (Z : Q.Trajectory) (τ : ℕ → ℝ),
        Stage.Allowed (S R) (H R) W out ∧
        (∀ i, |freq (e i) - R * Ω₀ i| ≤ 1/2) ∧
        (∀ m i, i ∈ activeAt m → freq (e i) ≤ A * Damping.Waits.freq R a (m/4)) ∧
        Join.EdgeFloor a R d T (L/2) (S R) (H R) out e Z τ ∧
        QuantitativeSolution (fun i => e i + 1) R a L A μ (H R) g
          (T * (Stage.count W * Stage.total a R (V R) (H R)))
          (D * (Stage.count W * Stage.total a R (V R) (H R))) Z.time Z.field := by
  obtain ⟨s,hs⟩ := reference_chain
  obtain ⟨μ,hμ,h⟩ := s.general_solver hs
  have hlu : s.lo < 18/5 * s.hi := by linarith only [s.box.lower,s.box.upper]
  refine ⟨s.a,s.lo,18/5*s.hi,s.paperCap,μ,s.grows,s.upper,s.box.pos,hlu,s.paper_cap,hμ,?_⟩
  intro ϑ hϑ
  obtain ⟨K,p,hp,z,hz,d,T,hd,hT,hsolve⟩ := h ϑ hϑ
  let B := profileConstant s.a s.A β₀ E₀
  have hB : 0 < B := profileConstant_pos s.grows s.A β₀ E₀
  have hD : 0 < Damping.Arcs.ceiling B := hB.trans_le (Damping.Arcs.ceiling_ge hB.le)
  refine ⟨Ω s.a 1 (18/5) (factors z),d,T,4 * Damping.Arcs.ceiling B * T,
    width K,Atomic.nominal_bounds hz,hd,hT,by positivity,?_⟩
  intro g V S H w
  filter_upwards [Atomic.arbitrary_edges w hμ hz hd hT
    (hsolve g V S H (w.restrict_cap s.original_cap))] with R hR
  obtain ⟨e,out,Q,ho,he,hu,hall⟩ := hR
  obtain ⟨Z⟩ := Q.extract
  obtain ⟨⟨τ,hτ⟩,hfield⟩ := hall Z
  exact ⟨e,out,Q,Z,τ,ho,he,hu,hτ,hfield⟩

/-- The exact square-root short waits and the shifted augmented weight.
One trajectory gives the weighted initial data, the closed-edge bound
and conservation at every preterminal time. -/
theorem weighted_family_edges :
    ∃ (a L U A μ d T : ℝ) (W : ℕ) (Ω₀ : Label → ℝ),
      1 < a ∧ a < 2 ∧ 0 < L ∧ L < U ∧ 2 + a * U ≤ A ∧
      0 < μ ∧ 0 < d ∧ 0 < T ∧ (∀ i, L * a^i.1 ≤ Ω₀ i ∧ Ω₀ i ≤ U * a^i.1) ∧
      ∀ χ : ℝ → ℝ, IsWeight χ → FiniteWeight χ → ∃ k : ℕ, 1 ≤ k ∧
      ∀ᶠ R : ℝ in atTop, ∃ (e : Label ↪ ℕ) (out : ℕ → ℕ)
        (Q : Approximation β₀ E₀ (fun _ => 0)) (Z : Q.Trajectory) (τ : ℕ → ℝ),
        Stage.Allowed (Atomic.rootWait a R) (Weights.wait χ a k R) W out ∧
        (∀ i, |freq (e i) - R * Ω₀ i| ≤ 1/2) ∧
        (∀ m i, i ∈ activeAt m → freq (e i) ≤ A * Damping.Waits.freq R a (m/4)) ∧
        Join.EdgeFloor a R d T (L/2) (Atomic.rootWait a R) (Weights.wait χ a k R)
          out e Z τ ∧
        FrequencyData (fun i => e i + 1) R a L A μ 16000 (Weights.wait χ a k R)
          (Z.field 0) (velocity Z.field 0) ∧
        Damping.String.PhysicalSingularity (fun _ => 0) χ Z.time (1001/2) Z.field ∧
        ∀ t ∈ Set.Ico 0 Z.time, doubledEnergy Z.field t = 2002000 := by
  obtain ⟨a,L,U,A,μ,ha,ha',hL,hU,hA,hμ,h⟩ := fixed_family_edges
  obtain ⟨Ω₀,d,T,D,W,hΩ,hd,hT,_,hbuild⟩ := h (1/2) (by norm_num)
  refine ⟨a,L,U,A,μ,d,T,W,Ω₀,ha,ha',hL,hU,hA,hμ,hd,hT,hΩ,?_⟩
  intro χ hw hf
  obtain ⟨k,hk,_,_,hg⟩ := schedule_for_clusters hw hf ha A
  have w := Atomic.weight_waits hw hf ha A k
  refine ⟨k,hk,?_⟩
  filter_upwards [hbuild _ _ _ _ w,hg,w.schedules] with R hR hshift hS
  obtain ⟨e,out,Q,Z,τ,ho,he,hu,hτ,hfield,_,hi,_⟩ := hR
  have hweight := hfield.weighted (φ := χ) hS hμ
    (tendsto_tail (augmented_integrable hf)) (by
      rintro (_|j) hj x hx hle
      · omega
      exact (hshift.2.2 j x hx hle).2)
  have hphysical := hweight.2.1
  rw [show (E₀/2)/β₀ = 1001/2 by norm_num] at hphysical
  rw [show E₀/β₀^2 = 2002000 by norm_num] at hi
  exact ⟨e,out,Q,Z,τ,ho,he,hu,hτ,hfield.data,hphysical,fun _ ht =>
    (hfield.conserved ht).trans hi⟩

end Kirchhoff.Threshold
