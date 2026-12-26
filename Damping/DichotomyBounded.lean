module

public import Damping.PowersThreshold
public import Damping.Statement
public import Damping.WaitsCriterion

@[expose] public section

/-!
# Bounded damping

The finite-integral criterion agrees with the quasi-analyticity threshold
of the undamped equation. The extended integral comparison needs no
monotonicity of the actual damping.
-/

open Set MeasureTheory

namespace Damping.Dichotomy

variable {γ δ φ ψ : ℝ → ℝ} {B : ℝ}

theorem bounded_converges_iff (hγ : Weight γ) (hb : ∀ x ≥ 1, γ x ≤ B)
    (hφ : Weight φ) :
    Converges γ φ ↔ IntegrableOn (fun x => φ x / x ^ 2) (Ici 1) :=
  (Powers.bounded_iff hγ.1 hγ.2 hb hφ.1 hφ.2).trans
    (integrableOn_Ici_iff_integrableOn_Ioi (f := fun x => φ x / x ^ 2)
      (μ := volume) (b := (1 : ℝ)) (by finiteness)).symm

theorem bounded_criterion_iff (hγ : MonotoneOn γ (Ici 0)) (hγ0 : ∀ x ≥ 0, 0 ≤ γ x)
    (hb : ∀ x ≥ 1, γ x ≤ B) (hφ : Weight φ) :
    Waits.criterion γ φ < ⊤ ↔ IntegrableOn (fun x => φ x / x ^ 2) (Ici 1) :=
  (Waits.finite_iff hγ hγ0 hφ.1 hφ.2).symm.trans
    (bounded_converges_iff ⟨hγ.mono (Ici_subset_Ici.mpr zero_le_one),
      fun x hx => hγ0 x (zero_le_one.trans hx)⟩ hb hφ)

/-- Pointwise comparison of both profiles on the high-frequency ray. -/
theorem criterion_mono (hδ : ∀ x ≥ 1, 0 ≤ δ x) (hψ : ∀ x ≥ 1, 0 ≤ ψ x)
    (hd : ∀ x ≥ 1, δ x ≤ γ x) (hw : ∀ x ≥ 1, ψ x ≤ φ x) :
    Waits.criterion δ ψ ≤ Waits.criterion γ φ := by
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_right (mul_le_mul (add_le_add le_rfl (hd _ hx))
    (add_le_add (hw _ hx) (hd _ hx)) (add_nonneg (hψ _ hx) (hδ _ hx))
    (add_nonneg zero_le_one ((hδ _ hx).trans (hd _ hx)))) (sq_nonneg x)

/-- Comparing with the two constant profiles covers arbitrary bounded
Borel multipliers, including jumps at the high-frequency cutoff. -/
theorem bounded_criterion_iff_of_nonneg (hγ : ∀ x ≥ 1, 0 ≤ γ x)
    (hb : ∀ x ≥ 1, γ x ≤ B) (hφ : Weight φ) :
    Waits.criterion γ φ < ⊤ ↔ IntegrableOn (fun x => φ x / x ^ 2) (Ici 1) := by
  have hB := (hγ 1 le_rfl).trans (hb 1 le_rfl)
  have hlo : Waits.criterion (fun _ => 0) φ ≤ Waits.criterion γ φ :=
    criterion_mono (fun _ _ => le_rfl) hφ.2 hγ (fun _ _ => le_rfl)
  have hhi : Waits.criterion γ φ ≤ Waits.criterion (fun _ => B) φ :=
    criterion_mono hγ hφ.2 hb (fun _ _ => le_rfl)
  have h0 := bounded_criterion_iff (γ := fun _ => 0) (B := 0)
    monotoneOn_const (fun _ _ => le_rfl) (fun _ _ => le_rfl) hφ
  have hc := bounded_criterion_iff (γ := fun _ => B) (B := B)
    monotoneOn_const (fun _ _ => hB) (fun _ _ => le_rfl) hφ
  exact ⟨fun hi => h0.mp (hlo.trans_lt hi), fun hi => hhi.trans_lt (hc.mpr hi)⟩

end Damping.Dichotomy
