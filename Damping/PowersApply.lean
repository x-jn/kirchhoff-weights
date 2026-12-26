module

public import Damping.Statement
public import Damping.PowersData
public import Damping.PowersInputs
public import Damping.PowersThreshold

@[expose] public section

/-!
# Specializing the analytic hypotheses to power damping

The profile and initial-data results in this file are unconditional.
The actual differential equation is treated in the corollary modules.
-/

noncomputable section

open Set Real MeasureTheory

namespace Damping.Powers

variable {δ σ : ℝ} {φ : ℝ → ℝ}

/-- The boundary `σ = 1/2` lies outside the regularity hypothesis of
Theorem 1.1 and inside the minorant regime of Theorem 2.1. -/
theorem regular_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) :
    RegularDamping (power δ σ) ↔ σ < 1/2 := by
  constructor
  · rintro ⟨_,_,θ,hθ,h⟩
    linarith only [hθ, (power_quotient_iff hδ hσ).mp h]
  · intro hlt
    exact ⟨power_mono hδ.le hσ, fun _ hx => power_nonneg hδ.le σ hx,
      2 * σ, by linarith, power_quotient_mono hδ.le hσ le_rfl⟩

theorem threshold_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) (hφ : Weight φ) :
    Converges (power δ σ) φ ↔
      σ < 1/4 ∧ IntegrableOn (fun x => φ x * x^(2*σ-2)) (Ioi 1) :=
  general_iff hδ hσ hφ.1 hφ.2

theorem global_profiles (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hlt : σ ≤ 1/2) :
    GlobalProfiles (power δ σ) (fun x => δ * √x) (fun _ => 0) := by
  obtain ⟨hg,hb,hc,hm,hl,_,_⟩ := power_global_input hδ hσ hlt
  exact ⟨hg, fun _ hx => (hb _ hx).1, ⟨δ, hδ.le, fun _ hx => (hb _ hx).2⟩,
    ⟨hm, fun _ hx => hδ.le.trans (hl _ hx).1⟩, hc, fun _ hx => (hl _ hx).2,
    ⟨monotoneOn_const, fun _ _ => le_rfl⟩, continuousOn_const,
    by simpa only [zero_add] using minorant_running hδ⟩

end Damping.Powers
