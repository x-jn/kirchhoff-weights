module

public import Weights.PhaseArbitraryCap
public import Weights.PhaseArbitraryZero
public import Weights.WaitSchedule
public import Damping.TerminalFamilyBounds
public import Damping.TerminalFamilyFourier

@[expose] public section

/-!
# The original undamped choice of the long wait

Only one shift is used, chosen before R. The short wait is exactly
the square root of the nominal frequency. The weight entering the
long wait is the positive augmentation of the prescribed weight.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Cascade Cascade.Factors Coupled Unified Damping.Clusters Filter
open Damping.Terminal (Approximation)

variable {a A : ℝ} {γ φ χ : ℝ → ℝ} {s : Certified γ φ}
    {p K : ℕ} [NeZero p] {z : Param p} {μ d T : ℝ}

def rootWait (a R : ℝ) (j : ℕ) := Real.sqrt (Damping.Waits.freq R a j)

theorem weight_waits (hw : IsWeight χ) (hf : FiniteWeight χ) (ha : 1 < a)
    (A : ℝ) (k : ℕ) :
    Stage.WaitFamily a A (1/2) (fun _ => 0) (fun _ _ => 1) (rootWait a) (Weights.wait χ a k) :=
  waits_zero A ha (wait_W1 hw.1 hw.2 hf ha k)
    ((wait_schedule hw hf ha k).mono fun _ h => h.finite) (wait_W2 hw.1 hw.2 hf ha k)

/-- Each labelled approximation has all weighted moments with one
common threshold in R. The constants in individual sums may vary. -/
theorem shift_for_weight (hw : IsWeight χ) (hf : FiniteWeight χ)
    (ha : 1 < a) (A : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧
      Stage.WaitFamily a A (1/2) (fun _ => 0) (fun _ _ => 1) (rootWait a) (Weights.wait χ a k) ∧
      ∀ᶠ R : ℝ in atTop, ∀ {β E L μ C : ℝ} {g : ℝ → ℝ} {Q : Approximation β E g}
        {e : Label → ℕ}, Q.LabelBound e R a L A μ C (Weights.wait χ a k R) →
        0 < μ → 0 ≤ C → Q.Moments χ := by
  obtain ⟨k,hk,_,_,hg⟩ := schedule_for_clusters hw hf ha A
  have w := weight_waits hw hf ha A k
  refine ⟨k,hk,w,?_⟩
  filter_upwards [hg,w.schedules] with R hR hs
  intro β E L μ C g Q e hlabel hμ hC
  refine hlabel.longBound.moments hs.rpos ha (hlabel.cap_pos hs) hμ hC
    (tendsto_tail (augmented_integrable hf)) (fun j => (hs.log_sq j).trans (hs.upper j)) ?_
  rintro (_|j) hj x hx hle
  · omega
  exact (hR.2.2 j x hx hle).2

/-- These quantifiers keep all geometric choices fixed before the
weight and the long wait. -/
def ZeroSolver (s : Certified γ φ) (μ : ℝ) (K : ℕ) (z : Param p) (d T : ℝ) : Prop :=
  ∀ H : ℝ → ℕ → ℝ,
    Stage.WaitFamily s.a s.A (1/2) (fun _ => 0) (fun _ _ => 1) (rootWait s.a) H →
      ∀ᶠ R : ℝ in atTop, ArbitrarySolverAt s μ K z d T R (fun _ => 0)
        (fun _ => 1) (rootWait s.a R) (H R)

theorem zero_weighted (hμ : 0 < μ) (hz : s.Selected μ K z)
    (hd : 0 < d) (hT : 0 < T) (h : ZeroSolver s μ K z d T)
    (hw : IsWeight χ) (hf : FiniteWeight χ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ R : ℝ in atTop,
      ∃ (Q : Approximation (1/2000) (1001/2000) (fun _ => 0)) (e : Label ↪ ℕ)
        (Z : Q.Trajectory),
        (∀ i, |freq (e i) - R * Ω s.a 1 (18/5) (factors z) i| ≤ 1/2) ∧
        Q.LabelBound e R s.a s.lo s.paperCap μ 4 (Weights.wait χ s.a k R) ∧
        Q.Moments χ ∧ Z.StrongConclusion χ ∧
        Damping.Terminal.FrequencyData (fun i => e i + 1) R s.a s.lo s.paperCap μ 16000
          (Weights.wait χ s.a k R) (Z.field 0) (velocity Z.field 0) := by
  obtain ⟨k,hk,w,hgood⟩ := shift_for_weight hw hf s.grows s.paperCap
  have hs := h _ (w.restrict_cap s.original_cap)
  refine ⟨k,hk,?_⟩
  filter_upwards [fixed_cap w hμ hz hd hT hs,hgood] with R hR hg
  obtain ⟨Q,e,he,hQ,_⟩ := hR
  obtain ⟨Z⟩ := Q.extract
  have hm := hg hQ hμ (by norm_num)
  refine ⟨Q,e,Z,he,hQ,hm,Z.strong (show (0:ℝ) ≤ 0 from le_rfl)
    (fun _ => by simp) (fun _ => le_rfl) hm,?_⟩
  rw [show (16000:ℝ) = (2/(1/2000))*4 by norm_num]
  exact Z.frequency_data hQ (by norm_num)

theorem zero_direction (hμ : 0 < μ) (hz : s.Selected μ K z)
    (hd : 0 < d) (hT : 0 < T) (h : ZeroSolver s μ K z d T) : FiniteDirection := by
  intro χ hw hf
  obtain ⟨_,_,hR⟩ := zero_weighted hμ hz hd hT h hw hf
  obtain ⟨_,_,_,_,_,_,_,hs,_⟩ := hR.exists
  exact hs.physical.undamped

end Kirchhoff.Weights.Phase.Atomic
