module

public import Weights.PhaseArbitrary
public import Weights.PhaseString
public import Unified.WaitFamily
public import Damping.TerminalFamilyData

@[expose] public section

/-!
# Rounded finite approximations for every sufficiently large real scale

The geometry is taken from the fixed certificate. The damping, the
three waiting arrays and the physical scale in the estimates are those
of the supplied family. The time and loss estimates are simultaneous
over every stopped generation.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Cascade Cascade.Factors Coupled Unified Damping.Clusters Filter Set
open Stage.Restore (profileConstant profileConstant_pos)

variable {γ φ g : ℝ → ℝ} {s : Certified γ φ} {p K : ℕ} [NeZero p] {z : Param p}
    {μ d T ϑ : ℝ} {V S H : ℝ → ℕ → ℝ}

local notation "β₀" => (1/2000 : ℝ)
local notation "E₀" => (1001/2000 : ℝ)
local notation "B₀" => profileConstant s.a s.A β₀ E₀
local notation "Ω₀" => Ω s.a 1 (18/5) (factors z)
local notation "rate₀" R => Stage.count (width K) * Stage.total s.a R (V R) (H R)

theorem arbitrary_chains (w : Stage.WaitFamily s.a s.A ϑ g V S H)
    (hμ : 0 < μ) (hz : s.Selected μ K z)
    (hs : ∀ᶠ R : ℝ in atTop, ArbitrarySolverAt s μ K z d T R g (V R) (S R) (H R)) :
    ∀ᶠ R : ℝ in atTop, ∃ e : Label ↪ ℕ,
      (∀ i, |freq (e i) - R * Ω₀ i| ≤ 1/2) ∧
      (∀ i, s.L⁻¹ * Damping.Waits.freq R s.a i.1 ≤ freq (e i) ∧
        freq (e i) ≤ s.A * Damping.Waits.freq R s.a i.1) ∧
      History.Chains s.a R β₀ (μ/4) μ E₀ d T s.A K (V R) (S R) (H R) g (carrier e) := by
  have hl : 0 < s.L := zero_lt_one.trans_le (le_max_left ..)
  have hp := prefix_chain_bounds (σ := Bool) (p := p) (E := E₀) (μ := μ)
    (d := d) (T := T) (W := width K) (γ := g) (β := β₀) (α := μ/4)
    w.toFamily (by norm_num) s.cap (inv_pos.mpr hl) (by positivity)
  filter_upwards [hs,hp,round_targets s.windows hz.chosen] with R hR hbuild hround
  obtain ⟨e,he,hcap⟩ := hround
  obtain ⟨b,θ,δ,ν,Z,N,B,Y,q,hk,hcorr⟩ := hR
  have hc : ∀ i, |carrier e i - R * Ω₀ i| ≤ 1 := fun i => (he i).trans (by norm_num)
  have hf := History.all_labels hk hc
  exact ⟨e,he,fun i => ⟨(hf i).2.1,hcap i⟩,hbuild e (fun i => (hf i).2.1)
    hcap (fun i => (hf i).2.2.2) ((hcorr _ hc).prefix hk hc)⟩

theorem arbitrary_exact (w : Stage.WaitFamily s.a s.A ϑ g V S H)
    (hμ : 0 < μ) (hz : s.Selected μ K z) (hd : 0 < d) (hT : 0 < T)
    (hs : ∀ᶠ R : ℝ in atTop, ArbitrarySolverAt s μ K z d T R g (V R) (S R) (H R)) :
    ∀ᶠ R : ℝ in atTop, ∃ (Q : Damping.Terminal.Approximation β₀ E₀ g) (e : Label ↪ ℕ),
      (∀ i, |freq (e i) - R * Ω₀ i| ≤ 1/2) ∧
      (∀ i, s.L⁻¹ * Damping.Waits.freq R s.a i.1 ≤ freq (e i) ∧
        freq (e i) ≤ s.A * Damping.Waits.freq R s.a i.1) ∧
      Q.B = Frequencies.fill e (Join.dataBound 4 μ (H R)) ∧
      (∀ N, Q.finish N ≤ T * (rate₀ R)) ∧
      ∀ N : ℕ, 0 < N → ∀ t ∈ Icc 0 (Q.finish N),
        E₀ - 4 * Damping.Arcs.ceiling B₀ * T * (rate₀ R) ≤
          Kirchhoff.modalEnergy β₀ (Q.X N) (Q.V N) t := by
  have hα : 0 < μ/4 := by positivity
  have hc := Join.small_after_fixing w.toFamily hα (show 0 < E₀ by norm_num) B₀ T (width K)
  filter_upwards [arbitrary_chains w hμ hz hs,hc] with R hR hbound
  obtain ⟨e,he,hcap,out,ho,C,hchain⟩ := hR
  obtain ⟨hw,hpaid,hsmall⟩ := hbound
  have hnonneg (i) : 0 ≤ g (Kirchhoff.freq (e i)) :=
    w.nonneg _ (by unfold Kirchhoff.freq; positivity)
  have hB : 0 ≤ B₀ := (profileConstant_pos s.grows s.A β₀ E₀).le
  have hg : Join.FiniteEstimates (e := e) (β := β₀) (γ := g)
      s.a R d T B₀ (μ/4) E₀ μ 4 (V R) (S R) (H R) out C := by
    refine ⟨fun n => (hchain n).initial,fun n => (hchain n).durations,
      fun n => (hchain n).units,fun n => (hchain n).windows,
      fun n => (hchain n).passive_nodes,?_⟩
    intro i hi hne
    exact Eventually.of_forall fun n => (hchain n).prepared i hi hne
  obtain ⟨Q,hQ,hDur,hX,hV⟩ := hg.approximation hw ho (by norm_num) (by norm_num) hnonneg
    hd hT hB hα (fun i => (hcap i).2) hpaid hsmall
  have hfinish (N : ℕ) : Q.finish N = Duration.start (C N).step
      (Join.boundary (S R) (H R) out N) := by
    rw [Damping.Terminal.Approximation.finish,hDur]
    exact Join.start_spans (Join.boundary_zero ..) le_rfl
  refine ⟨Q,e,he,hcap,hQ,fun N => (hfinish N).trans_le ((hchain N).end_upper hw ho hT),?_⟩
  intro N hN t ht
  rw [hfinish N] at ht
  rw [hX,hV,Join.total]
  have hmono := (C N).motion.solves.energy_antitoneOn ordConnected_Icc
    (fun i _ => mul_nonneg (Real.sqrt_nonneg β₀) (hnonneg i))
    ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2
  linarith only [hmono,(hchain N).endpoint hN,(hchain N).loss_upper hw ho hB hT]

theorem arbitrary_bounds (w : Stage.WaitFamily s.a s.A ϑ g V S H)
    (hμ : 0 < μ) (hz : s.Selected μ K z) (hd : 0 < d) (hT : 0 < T)
    (hs : ∀ᶠ R : ℝ in atTop, ArbitrarySolverAt s μ K z d T R g (V R) (S R) (H R)) :
    ∀ᶠ R : ℝ in atTop, ∃ (Q : Damping.Terminal.Approximation β₀ E₀ g) (e : Label → ℕ),
      Q.LabelBound e R s.a (2*s.L⁻¹) s.A μ 4 (H R) := by
  filter_upwards [arbitrary_exact w hμ hz hd hT hs] with R hR
  obtain ⟨Q,e,_,hcap,hfill,_⟩ := hR
  refine ⟨Q,e,e.injective,?_,?_,?_⟩
  · rw [show 2*s.L⁻¹/2 = s.L⁻¹ by ring]
    exact hcap
  · intro n hn
    rw [hfill,Frequencies.fill_off e _ hn]
  intro i hi hne
  rw [hfill,Frequencies.fill_apply,Join.dataBound,
    ite_eq_left (show 1 ≤ i.1 ∧ i ≠ (1,.F) from ⟨hi,hne⟩)]

end Kirchhoff.Weights.Phase.Atomic
