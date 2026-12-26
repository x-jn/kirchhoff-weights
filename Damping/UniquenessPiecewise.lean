module

public import Weights.ClusterPackets
public import Weights.ClusterExistence

@[expose] public section

/-!
# Concatenating finite packet flights in a single time variable

Division by the local time unit removes it from both phase parameters.
Uniqueness after gluing recovers equality on the entire closed edge,
including the two endpoint values.
-/

noncomputable section
namespace Damping.Clusters

open MeasureTheory Set Kirchhoff.Weights.Cluster

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β : ℝ}

theorem unscale_arc {ρ a D : ℝ} {Z : ℝ → Packets σ r}
    (hρ : 0 < ρ) (hz : OnArc ν β (phase σ r ρ) Z (Icc 0 D)) :
    OnArc ν β (phase σ r 1) (fun t => Z ((t-a)/ρ)) (Icc a (a+ρ*D)) := by
  let θ := fun t => (t-a)/ρ
  have hmap : MapsTo θ (Icc a (a+ρ*D)) (Icc 0 D) := by
    intro t ht
    exact ⟨div_nonneg (sub_nonneg.mpr ht.1) hρ.le,
      (div_le_iff₀' hρ).mpr (sub_le_iff_le_add'.mpr ht.2)⟩
  intro t ht
  have hd : HasDerivWithinAt θ (1/ρ) (Icc a (a+ρ*D)) t :=
    ((hasDerivWithinAt_id t _).sub_const a).div_const ρ
  apply ((hz _ (hmap ht)).scomp t hd hmap).congr_deriv
  funext i
  apply ContinuousMap.ext
  intro q
  simp only [Pi.smul_apply, smul_apply, field, frozen_apply]
  apply Prod.ext <;> simp [phase, θ, smul_eq_mul] <;> field_simp

theorem concatenate_arcs {N : ℕ} {ρ D τ : ℕ → ℝ} {Z : ℕ → ℝ → Packets σ r}
    (h₀ : τ 0 = 0)
    (hρ : ∀ j < N+1, 0 < ρ j) (hD : ∀ j < N+1, 0 < D j)
    (hτ : ∀ j < N+1, τ (j+1) = τ j + ρ j * D j)
    (hz : ∀ j < N+1, OnArc ν β (phase σ r (ρ j)) (Z j) (Icc 0 (D j)))
    (hjoin : ∀ j < N, Z j (D j) = Z (j+1) 0) :
    ∃ W : ℝ → Packets σ r, OnArc ν β (phase σ r 1) W (Icc 0 (τ (N+1))) ∧
      ∀ j < N+1, ∀ t ∈ Icc (τ j) (τ (j+1)), W t = Z j ((t - τ j) / ρ j) := by
  have hmono : ∀ k ≤ N+1, ∀ j ≤ k, τ j ≤ τ k := by
    intro k
    induction k with
    | zero =>
      intro _ j hj
      rw [Nat.eq_zero_of_le_zero hj]
    | succ k ih =>
      intro hk j hj
      rcases hj.eq_or_lt with he|he
      · rw [he]
      refine (ih (Nat.le_of_succ_le hk) j (Nat.le_of_lt_succ he)).trans ?_
      rw [hτ k hk]
      exact le_add_of_nonneg_right (mul_pos (hρ k hk) (hD k hk)).le
  have hscaled (j : ℕ) (hj : j < N+1) :
      OnArc ν β (phase σ r 1) (fun t => Z j ((t - τ j) / ρ j)) (Icc (τ j) (τ (j+1))) := by
    rw [hτ j hj]
    exact unscale_arc (hρ j hj) (hz j hj)
  induction N with
  | zero =>
    refine ⟨fun t => Z 0 ((t - τ 0) / ρ 0),?_,?_⟩
    · simpa only [h₀] using hscaled 0 (by decide)
    intro j hj t _
    have hj' : j = 0 := by omega
    subst j
    rfl
  | succ k ih =>
    obtain ⟨W,hW,hW'⟩ := ih (fun j hj => hρ j (by omega)) (fun j hj => hD j (by omega))
      (fun j hj => hτ j (by omega)) (fun j hj => hz j (by omega))
      (fun j hj => hjoin j (by omega)) (fun i hi => hmono i (by omega))
      (fun j hj => hscaled j (by omega))
    have hm₀ : 0 ≤ τ (k+1) := h₀ ▸ hmono (k+1) (by omega) 0 (Nat.zero_le _)
    have hm₁ := hmono (k+1+1) le_rfl (k+1) (Nat.le_succ _)
    have he : W (τ (k+1)) = Z (k+1) ((τ (k+1) - τ (k+1)) / ρ (k+1)) := by
      have he' : (τ (k+1) - τ k) / ρ k = D k := by
        rw [hτ k (by omega), add_sub_cancel_left, mul_div_cancel_left₀ _ (hρ k (by omega)).ne']
      rw [hW' k (by omega) _ (right_mem_Icc.mpr (hmono (k+1) (by omega) k (by omega))),
        he', hjoin k (by omega), sub_self, zero_div]
    have hV := hscaled (k+1) (by omega)
    obtain ⟨R,hr,hR⟩ := hW.glue hV hm₀ hm₁ he
    have hl := (hR.mono (Icc_subset_Icc_right hm₁)).unique hW hr
    have hr' := (hR.mono (Icc_subset_Icc_left hm₀)).unique hV
      ((hl (right_mem_Icc.mpr hm₀)).trans he)
    refine ⟨R,hR,?_⟩
    intro j hj t ht
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with he'|hj'
    · subst j
      exact hr' ht
    refine (hl ?_).trans (hW' j hj' t ht)
    exact ⟨(h₀.symm.trans_le (hmono j (by omega) 0 (Nat.zero_le j))).trans ht.1,
      ht.2.trans (hmono (k+1) (by omega) (j+1) hj')⟩

end Damping.Clusters
