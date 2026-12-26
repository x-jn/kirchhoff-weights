module

public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sequences

@[expose] public section

/-! # A common subsequence for all fixed oscillators

The frequencies may be unbounded. The Lipschitz constant for each oscillator
is fixed while the truncation index varies. Compact convergence is obtained for
the whole countable family at once using the compact-open topology.
-/

noncomputable section

namespace Kirchhoff

open Set Filter
open scoped Topology NNReal

/-- Arzelà–Ascoli on the whole time axis, in the topology of compact convergence. -/
theorem isCompact_bounded_lipschitz (L : ℝ≥0) (B : ℝ) :
    IsCompact {f : C(ℝ, ℝ) | LipschitzWith L f ∧ ∀ t, |f t| ≤ B} := by
  let S := {f : C(ℝ, ℝ) | LipschitzWith L f ∧ ∀ t, |f t| ≤ B}
  apply ArzelaAscoli.isCompact_of_equicontinuous S
  · have he : ContinuousMap.toFun '' S =
        {f : ℝ → ℝ | ∀ t, f t ∈ Icc (-B) B} ∩ {f | LipschitzWith L f} := by
      ext f
      constructor
      · rintro ⟨g, ⟨hg, hB⟩, rfl⟩
        exact ⟨fun t => abs_le.mp (hB t), hg⟩
      · rintro ⟨hB, hf⟩
        exact ⟨⟨f, hf.continuous⟩, ⟨hf, fun t => abs_le.mpr (hB t)⟩, rfl⟩
    rw [he]
    exact (isCompact_pi_infinite fun _ => isCompact_Icc).inter_right
      (isClosed_setOfPred_lipschitzWith L)
  · exact (LipschitzWith.uniformEquicontinuous (fun f : S => (f.val : ℝ → ℝ)) L
      (fun f => f.property.1)).equicontinuous

/-- One extraction works for a countable index set, with the same bounds in the limit.
Each coordinate can use its own Lipschitz constant and amplitude bound. -/
theorem diagonal_compact_lipschitz {ι : Type*} [Countable ι] {a : ℕ → ℝ → ι → ℝ}
    {L : ι → ℝ≥0} {B : ι → ℝ}
    (hLip : ∀ i N, LipschitzWith (L i) (fun t => a N t i))
    (hb : ∀ N t i, |a N t i| ≤ B i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : ℝ → ι → ℝ,
      (∀ i, LipschitzWith (L i) (fun t => x t i)) ∧
      (∀ t i, |x t i| ≤ B i) ∧
      ∀ K : Set ℝ, IsCompact K → ∀ i,
        TendstoUniformlyOn (fun N t => a (φ N) t i) (fun t => x t i) atTop K := by
  let seq (N : ℕ) (i : ι) : C(ℝ, ℝ) := ⟨fun t => a N t i, (hLip i N).continuous⟩
  have hc := isCompact_pi_infinite (fun i => isCompact_bounded_lipschitz (L i) (B i))
  obtain ⟨y, hy, φ, hφ, hlim⟩ := hc.tendsto_subseq (x := seq)
    (fun N i => ⟨hLip i N, fun t => hb N t i⟩)
  refine ⟨φ, hφ, fun t i => y i t, fun i => (hy i).1, fun t i => (hy i).2 t, ?_⟩
  intro K hK i
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (tendsto_pi_nhds.mp hlim i) K hK

/-- A single subsequence converges uniformly on every bounded time interval
in every fixed real coordinate. -/
theorem diagonal_lipschitz {a : ℕ → ℝ → ℕ → ℝ}
    (hLip : ∀ n, ∃ L : ℝ≥0, ∀ N, LipschitzWith L (fun t => a N t n))
    (hb : ∃ C : ℝ, ∀ N t n, |a N t n| ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : ℝ → ℕ → ℝ,
      ∀ τ ≥ 0, ∀ n,
        TendstoUniformlyOn (fun N t => a (φ N) t n) (fun t => x t n) atTop (Icc 0 τ) := by
  choose L hL using hLip
  obtain ⟨C, hC⟩ := hb
  obtain ⟨φ, hφ, x, _, _, hx⟩ :=
    diagonal_compact_lipschitz (a := a) (B := fun _ => C) hL hC
  exact ⟨φ, hφ, x, fun _ _ => hx _ isCompact_Icc⟩

end Kirchhoff
