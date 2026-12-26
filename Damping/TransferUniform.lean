module

public import Damping.TransferOriginal
public import Damping.SparseBudget

@[expose] public section

/-!
# Uniform order of choices for the original square-root schedule

First fix the model and the multiplicative frequency window. Then fix
the bandwidth and tame tolerance. The lower threshold on R can depend
on the extra-wait cap and the chosen majorant, and is common to every
label, truncation, parameter array and trial.
-/

noncomputable section
namespace Damping.Transfer.Undamped

open Kirchhoff.Weights
open Kirchhoff.Weights.StageWeight (frequency short steps mark)
open Kirchhoff.Weights.Phase (outgoing ProductBound)
open Damping.Transfer.Modal (Guide Trial Long)
open Filter
open scoped Topology

variable {a B C T m J Y M r α : ℝ}

theorem uniform (hc : Constants C T m J Y M)
    (ha : 1 < a) (hα : 0 < α) (hB : 1 ≤ B) (hr : 0 ≤ r) (hr' : r < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ ∧
    ∀ {φ : ℝ → ℝ}, IsWeight φ → FiniteWeight φ → ∀ k W : ℕ, ∀ᶠ R : ℝ in atTop,
    ∀ {ι : Type*} [DecidableEq ι] {Q : Set (ℝ × ℝ)}
      (F : Modal.Trace ι) (X : Guide ι Q) (P : Old.Reference Q)
      (e : ℕ → ℕ) (n l : ℕ) (b L ε ω : ℝ),
      let H := wait φ a k R
      let S := short a R
      let p := outgoing S H e
      let D := steps a R H e
      let U := plane (actual F a R ω H e) n
      (∀ j, e j ≤ W) →
      F.base ≤ 1 → F.friction ω = 0 →
      ω ∈ Set.Icc (B⁻¹ * frequency a R l) (B * frequency a R l) →
      Trial F X a R b L C T m J M ε κ 1 S H p n →
      Long F X P S H p Y r n → P.Regular Y →
      ProductBound U 0 (min (mark D (4*(l-K))) n)
        (pastConst (2*M) a B⁻¹ * Real.exp (α/64 * H (l-1))) ∧
      ProductBound U (min (mark D (4*(l+K+1))) n) n (Real.exp (α/16 * S l)) := by
  have hB₀ := zero_lt_one.trans_le hB
  have hi := inv_pos.mpr hB₀
  obtain ⟨R₀,hlog⟩ := eventually_atTop.mp log_bound
  filter_upwards [eventually_width ha (by norm_num : (1:ℝ)/2 < 1) hi hB hc.pos hα r]
    with K hk
  filter_upwards [Sparse.fixed_budgets (a := a) hc] with κ hb
  refine ⟨hb.1,?_⟩
  intro φ hφ hf k W
  filter_upwards [hb.2 (family hφ hf ha k) α hα B r W,
    wait_schedule hφ hf ha k,eventually_ge_atTop R₀] with R h₁ hw hR
  intro ι _ Q F X P e n l b L ε ω H S p D U he hβ hγ hω ht hL hP
  have hlabel : Modal.Label a R F.base B B⁻¹ ω F.friction 1 l :=
    ⟨hβ,hB,hi,hω.1,hω.2,(inv_mul_le_iff₀ hB₀).mp hω.1,hγ.ge,by simp [hγ]⟩
  have h := exterior (s := min (mark D (4*(l-K))) n) (t := mark D (4*(l+K+1)))
    hw (fun _ hx => hlog _ (hR.trans hx)) he ht hc h₁ hk hα hγ hlabel
    hr hr' hL hP (min_le_left _ n) (min_le_right _ n) le_rfl
  refine ⟨h.1,?_⟩
  rcases le_total (mark D (4*(l+K+1))) n with hcut|hcut
  · rw [min_eq_left hcut]
    exact h.2.2
  rw [min_eq_right hcut]
  exact (ProductBound.empty U _).mono
    (Real.one_le_exp (mul_nonneg (by positivity) (Old.short_positive hw _).le))

end Damping.Transfer.Undamped
