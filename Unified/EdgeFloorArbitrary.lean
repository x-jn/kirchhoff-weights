module

public import Unified.EdgeFloor
public import Damping.TerminalFamilyCap

@[expose] public section

/-!
# Simultaneous closed-edge estimates at every sufficiently large scale

The rounded carriers, long waits, prefix estimates, and limiting field
are fixed together. Both the spatial and modal statements refer to this
same solution, with no additional extraction of scales.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Cascade Cascade.Factors Coupled Unified Damping.Clusters Damping.Terminal Filter Set
open Stage.Restore (profileConstant profileConstant_pos)

variable {γ φ g : ℝ → ℝ} {s : Certified γ φ} {p K : ℕ} [NeZero p] {z : Param p}
    {μ d T ϑ : ℝ} {V S H : ℝ → ℕ → ℝ}

local notation "β₀" => (1/2000 : ℝ)
local notation "E₀" => (1001/2000 : ℝ)
local notation "B₀" => profileConstant s.a s.A β₀ E₀
local notation "Ω₀" => Ω s.a 1 (18/5) (factors z)
local notation "rate₀" R => Stage.count (width K) * Stage.total s.a R (V R) (H R)
local notation "loss₀" R => 4 * Damping.Arcs.ceiling B₀ * T * (rate₀ R)

/-- The active lower bound and all estimates for the real string hold
for each compactness limit of one family of finite corrections. -/
theorem arbitrary_edges (w : Stage.WaitFamily s.a s.paperCap ϑ g V S H)
    (hμ : 0 < μ) (hz : s.Selected μ K z) (hd : 0 < d) (hT : 0 < T)
    (hs : ∀ᶠ R : ℝ in atTop, ArbitrarySolverAt s μ K z d T R g (V R) (S R) (H R)) :
    ∀ᶠ R : ℝ in atTop, ∃ (e : Label ↪ ℕ) (out : ℕ → ℕ) (Q : Approximation β₀ E₀ g),
      Stage.Allowed (S R) (H R) (width K) out ∧
      (∀ i, |freq (e i) - R * Ω₀ i| ≤ 1/2) ∧
      (∀ m i, i ∈ activeAt m → freq (e i) ≤ s.paperCap * Damping.Waits.freq R s.a (m/4)) ∧
      ∀ Z : Q.Trajectory,
        (∃ τ, Join.EdgeFloor s.a R d T (s.lo/2) (S R) (H R) out e Z τ) ∧
        QuantitativeSolution (fun i => e i + 1) R s.a s.lo s.paperCap μ (H R) g
          (T * (rate₀ R)) (loss₀ R) Z.time Z.field := by
  have hα : 0 < μ/4 := by positivity
  have hc := Join.small_after_fixing w.toFamily hα (show 0 < E₀ by norm_num) B₀ T (width K)
  filter_upwards [arbitrary_chains (w.restrict_cap s.original_cap) hμ hz hs,hc,s.windows 1]
    with R hR hbound hread
  obtain ⟨e,he,hcap,out,ho,C,hchain⟩ := hR
  rw [scale_lower s] at hcap
  obtain ⟨hw,hpaid,hsmall⟩ := hbound
  have hnonneg (i) : 0 ≤ g (freq (e i)) := w.nonneg _ (freq_pos _).le
  have hB := (profileConstant_pos s.grows s.A β₀ E₀).le
  have hg : Join.FiniteEstimates (e := e) (β := β₀) (γ := g)
      s.a R d T B₀ (μ/4) E₀ μ 4 (V R) (S R) (H R) out C := by
    refine ⟨fun n => (hchain n).initial,fun n => (hchain n).durations,
      fun n => (hchain n).units,fun n => (hchain n).windows,
      fun n => (hchain n).passive_nodes,?_⟩
    intro i hi hne
    exact Eventually.of_forall fun n => (hchain n).prepared i hi hne
  obtain ⟨Q,hfill,hDur,hX,hV⟩ := hg.approximation hw ho (by norm_num) (by norm_num) hnonneg
    hd hT hB hα (fun i => (hcap i).2) hpaid hsmall
  have hr : Join.Recorded (e := e) (γ := g) C Q := ⟨hDur,hX,hV⟩
  have hu (j : ℕ) : s.A * Damping.Waits.freq R s.a j ≤
      s.paperCap * Damping.Waits.freq R s.a j :=
    mul_le_mul_of_nonneg_right s.original_cap (Damping.Waits.freq_pos hw.rpos hw.apos j).le
  have hlabel : Q.LabelBound e R s.a s.lo s.paperCap μ 4 (H R) := by
    refine ⟨e.injective,fun i => ⟨(hcap i).1,(hcap i).2.trans (hu _)⟩,?_,?_⟩
    · intro n hn
      rw [hfill,Frequencies.fill_off e _ hn]
    intro i hi hne
    rw [hfill,Frequencies.fill_apply,Join.dataBound,
      ite_eq_left (show 1 ≤ i.1 ∧ i ≠ (1,.F) from ⟨hi,hne⟩)]
  have hreading := hread.2 p (factors z) hz.chosen.box_mem (carrier e) (carrier e)
    (fun i => (he i).trans (by norm_num)) (fun i => by simp)
  refine ⟨e,out,Q,ho,he,fun m i hi => (hreading.2.1 m i hi).trans (hu _),?_⟩
  intro Z
  obtain ⟨τ,hτ,_⟩ := hg.tailfloor hr hw hd hB hα hsmall
    (half_pos s.box.pos) (fun i => (hcap i).1) Z
  have hfield := Z.family_solution w hw hμ (by norm_num : (0:ℝ) ≤ 4) hlabel
  rw [show (2/β₀)*4 = 16000 by norm_num] at hfield
  refine ⟨⟨τ,hτ⟩,hfield,Z.family_cost hfield
    (fun N => (hr.finish_eq N).trans_le ((hchain N).end_upper hw ho hT)) ?_⟩
  intro N hN t ht
  rw [hr.finish_eq,Join.nodeTime] at ht
  rw [hX,hV,Join.total]
  have hmono := (C N).motion.solves.energy_antitoneOn ordConnected_Icc
    (fun i _ => mul_nonneg (Real.sqrt_nonneg β₀) (hnonneg i))
    ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2
  linarith only [hmono,(hchain N).endpoint hN,(hchain N).loss_upper hw ho hB hT]

end Kirchhoff.Weights.Phase.Atomic
