module

public import Unified.RestoreBands
public import Weights.PhaseInduction

@[expose] public section

/-!
# Applying the protected tests to a trial

The selected bands may carry a sharper upper bound or a larger
expansion than the common constants used by the recovery step.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Directions
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore

variable {S H U : ℕ → ℝ} {e : ℕ → ℕ} {r : HalfStay.Route}
    {a R α β μ C C' c c' θ θ' Z Z' : ℝ} {M K : ℕ}
    {T P : Label → ℕ → Op}

theorem line_weaken {A : ℕ → Op} {g : ℕ → ℝ} {v : Plane} {N : ℕ}
    (h : LineControl A (magnitude g) N v C c θ)
    (hC : C ≤ C') (hc : c' ≤ c) (ht : θ ≤ θ') :
    LineControl A (magnitude g) N v C' c' θ' := by
  refine ⟨fun i j hij => (h.1 i j hij).trans hC,?_,h.2.2.trans ht⟩
  have hp : 0 ≤ divisor (magnitude g) 0 N :=
    Finset.prod_nonneg fun _ _ => abs_nonneg _
  exact (mul_le_mul_of_nonneg_right hc hp).trans h.2.1

theorem bands_weaken (h : PreparedBands r S H e K M P C c θ μ)
    (hC : C ≤ C') (hc : c' ≤ c) (ht : θ ≤ θ') :
    PreparedBands r S H e K M P C' c' θ' μ := by
  intro i
  obtain ⟨⟨hl,hr⟩,hs⟩ := h i
  exact ⟨⟨fun hi v hv hm => line_weaken (hl hi v hv hm) hC hc ht,
    fun hi v hv hm => line_weaken (hr hi v hv hm) hC hc ht⟩,hs⟩

theorem step_weaken (h : StepClose a R α U S H e K M T P Z)
    (hw : Schedule a R U S H) (hZ : Z ≤ Z') :
    StepClose a R α U S H e K M T P Z' :=
  fun i j hj s h₁ h₂ => (h i j hj s h₁ h₂).trans
    (mul_le_mul_of_nonneg_right hZ (hw.weight_pos ..).le)

variable {σ : Type} {p : ℕ} [NeZero p] {cl : Clock σ p (M+1)}
    {ω δ : Label → ℝ} {sign τ w m L D : ℕ → ℝ}
    {ι : Type*} {x : ι → cl.Path} {runs : ι → Run}
    {n : ℕ} {B q η d A : ℝ}

theorem bands_of_steps (h : cl.Passage a R β ω δ sign L τ w m x runs)
    (hw : Schedule a R U cl.short cl.long)
    (hsel : Protected r a R α U cl.short cl.long e K M n T P η D B q d A C c θ μ Z')
    (hs : ∀ t, StepClose a R α U cl.short cl.long (schedule cl.short cl.long e M n)
      K M P (cl.reduced a R β ω δ (runs t)) Z)
    (hZ : Z ≤ Z') (hC : C ≤ C') (hc : c' ≤ c) :
    ∀ t, StepClose a R α U cl.short cl.long (schedule cl.short cl.long e M n)
      K M P (cl.reduced a R β ω δ (runs t)) Z' ∧
      PreparedBands r cl.short cl.long (schedule cl.short cl.long e M n) K (M+1)
        (cl.reduced a R β ω δ (runs t)) C' c' θ μ := by
  intro t
  have ht := step_weaken (hs t) hw hZ
  have hx := hsel.2.2 _ ((h.launch t).reduced_det (h.stop t)) ht
  exact ⟨ht,bands_weaken hx.2.2.2 hC hc le_rfl⟩

end Damping.Sparse
