module

public import Kirchhoff.Cascade.Residual
public import Kirchhoff.Cascade.Gluing

@[expose] public section

/-!
# Residual estimates on a section indexed by the retained slots

The chart can have any finite set of slots. Only the slot of the
external row enters the additional exponential weight. Reindexing the
physical modes therefore has no effect on any of the estimates.
-/

noncomputable section

namespace Kirchhoff.Cascade.Residual

open Set Filter Gluing Gaussian
open scoped Topology ContDiff

variable {S : Type*} [Fintype S]
  {F : (S → Pair) → S → Pair} {T : (S → Pair) → Pair →L[ℝ] Pair}
  {K : Set (S → Pair)} {p q Y : S → Pair} {i : S} {A : Pair →L[ℝ] Pair}
  {κ M L α μ η : ℝ}

/-- Internal rows and all rows on a central flight share the same scale. -/
theorem chart_small
    (hK : IsCompact K) (hF : ∀ p ∈ K, ContDiffAt ℝ 2 F p)
    (hκ : 0 < κ) (hM : 0 ≤ M) (hη : 0 < η) :
    ∀ᶠ J : ℕ in atTop, ∀ (j : ℕ) (p q Y : S → Pair),
      segment ℝ p q ⊆ K → ‖q - p‖ ≤ δ κ J j → ‖Y - F q‖ ≤ M * δ κ J j ^ 2 →
      ∀ i : S, ‖residual F p q Y i‖ ≤ η * δ κ J j := by
  filter_upwards [ordinary_small hK hF hκ hM hη] with J h j p q Y hsub hpq hY i
  exact (norm_le_pi_norm _ i).trans
    ((div_le_iff₀ (delta_pos ..)).mp (h j p q Y hsub hpq hY))

/-- A factorization in a neighbourhood of the reference suffices to
identify its derivative. No derivative of the perturbed transfer is used. -/
theorem row_derivative (hF : DifferentiableAt ℝ F p) (hT : DifferentiableAt ℝ T p)
    (he : ∀ᶠ x in 𝓝 p, F x i = T x (x i)) (v : S → Pair) :
    fderiv ℝ F p v i = T p (v i) + fderiv ℝ T p v (p i) := by
  let P : (S → Pair) →L[ℝ] Pair := ContinuousLinearMap.proj i
  have h : (fun x => F x i) =ᶠ[𝓝 p] (fun x => T x (P x)) := he
  change ((ContinuousLinearMap.proj i).comp (fderiv ℝ F p)) v = _
  rw [← fderiv_apply hF, h.fderiv_eq, fderiv_clm_apply hT P.differentiableAt, P.fderiv]
  rfl

theorem row_identity (hF : DifferentiableAt ℝ F p) (hT : DifferentiableAt ℝ T p)
    (he : ∀ᶠ x in 𝓝 p, F x i = T x (x i)) (hY : Y i = A (q i)) :
    residual F p q Y i = residual T p q (T q) (p i) +
      (T q - T p) (q i - p i) + (A - T q) (q i) := by
  have subapp (f g : Pair →L[ℝ] Pair) (z : Pair) : (f-g) z = f z - g z := rfl
  simp only [residual, Pi.sub_apply, row_derivative hF hT he, hY, he.self_of_nhds,
    subapp, map_sub]
  abel

variable {C ε d d' : ℝ}

/-- Internal or central rows with a common bound on the second derivative. -/
theorem chart_bound (hF : ∀ x ∈ segment ℝ p q, ContDiffAt ℝ 2 F x)
    (hFF : ∀ x ∈ segment ℝ p q, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hpq : ‖q-p‖ ≤ ε) (hY : ‖Y - F q‖ ≤ M * ε ^ 2) (i : S) :
    ‖residual F p q Y i‖ ≤ (C + M) * ε ^ 2 :=
  (norm_le_pi_norm _ i).trans (internal hF hFF hpq hY)

/-- A form of the homogeneous estimate prior to applying the exponential weights. -/
theorem row_bound (hF : ∀ x ∈ segment ℝ p q, ContDiffAt ℝ 2 F x)
    (hT : ∀ x ∈ segment ℝ p q, ContDiffAt ℝ 2 T x)
    (hTF : ∀ x ∈ segment ℝ p q, ‖fderiv ℝ T x‖ ≤ C)
    (hTT : ∀ x ∈ segment ℝ p q, secondNorm T x ≤ C)
    (hpq : ‖q-p‖ ≤ ε)
    (he : ∀ᶠ x in 𝓝 p, F x i = T x (x i)) (hY : Y i = A (q i))
    (hA : ‖A - T q‖ ≤ M * ε ^ 2) :
    ‖residual F p q Y i‖ ≤
      C * ε ^ 2 * ‖p i‖ + C * ε * ‖q i - p i‖ + M * ε ^ 2 * ‖q i‖ := by
  have hC := (norm_nonneg (fderiv ℝ T p)).trans (hTF p (left_mem_segment ..))
  have hT₁ : ∀ x ∈ segment ℝ p q, DifferentiableAt ℝ T x :=
    fun x hx => (hT x hx).differentiableAt (by decide)
  have hL : ‖T q - T p‖ ≤ C * ε :=
    ((convex_segment p q).norm_image_sub_le_of_norm_fderiv_le hT₁ hTF
      (left_mem_segment ..) (right_mem_segment ..)).trans (mul_le_mul_of_nonneg_left hpq hC)
  have hQ : ‖residual T p q (T q)‖ ≤ C * ε ^ 2 :=
    (quadratic hT hTT).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hpq 2) hC)
  have op {Z : Pair →L[ℝ] Pair} {U : ℝ} (h : ‖Z‖ ≤ U) (y : Pair) : ‖Z y‖ ≤ U * ‖y‖ :=
    (Z.le_opNorm y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [row_identity ((hF _ (left_mem_segment ..)).differentiableAt (by decide))
    (hT₁ _ (left_mem_segment ..)) he hY]
  exact (norm_add_le ..).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add (op hQ _) (op hL _))) (op hA _))

/-- External row with the exponential weight at the receiving node. -/
theorem external_bound (hF : ∀ x ∈ segment ℝ p q, ContDiffAt ℝ 2 F x)
    (hT : ∀ x ∈ segment ℝ p q, ContDiffAt ℝ 2 T x)
    (hTF : ∀ x ∈ segment ℝ p q, ‖fderiv ℝ T x‖ ≤ C)
    (hTT : ∀ x ∈ segment ℝ p q, secondNorm T x ≤ C)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hα : 0 ≤ α) (hμ : α ≤ μ) (hε : ε ≤ 1)
    (hpq : ‖q - p‖ ≤ ε)
    (he : ∀ᶠ x in 𝓝 p, F x i = T x (x i)) (hY : Y i = A (q i))
    (hA : ‖A - T q‖ ≤ M * ε ^ 2) (hd : 0 ≤ d) (hd' : d' ≤ d + 1)
    (hz : ‖q i - p i‖ ≤ ε * Real.exp (-α * d))
    (hp : ‖p i‖ ≤ L * Real.exp (-μ * d)) :
    ‖residual F p q Y i‖ ≤
      (C + C * L + M * (L + 1)) * Real.exp α * ε ^ 2 * Real.exp (-α * d') := by
  have hC := (norm_nonneg (fderiv ℝ T p)).trans (hTF p (left_mem_segment ..))
  have hε₀ := (norm_nonneg _).trans hpq
  have hp' : ‖p i‖ ≤ L * Real.exp (-α * d) :=
    hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hμ) hd)) hL)
  have hq : ‖q i‖ ≤ (L + 1) * Real.exp (-α * d) := by
    rw [add_mul, one_mul]
    calc
      ‖q i‖ = ‖p i + (q i - p i)‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le ..).trans
        (add_le_add hp' (hz.trans (mul_le_of_le_one_left (Real.exp_pos _).le hε)))
  refine (row_bound hF hT hTF hTT hpq he hY hA).trans ?_
  calc
    _ ≤ C * ε ^ 2 * (L * Real.exp (-α * d)) +
        C * ε * (ε * Real.exp (-α * d)) +
        M * ε ^ 2 * ((L + 1) * Real.exp (-α * d)) := by gcongr
    _ = (C + C * L + M * (L + 1)) * ε ^ 2 * Real.exp (-α * d) := by ring
    _ ≤ (C + C * L + M * (L + 1)) * ε ^ 2 *
        (Real.exp α * Real.exp (-α * d')) :=
      mul_le_mul_of_nonneg_left (adjacent hα hd') (by positivity)
    _ = _ := by ring

/-- On a compact branch this normalized estimate holds uniformly over
all generations. -/
theorem external_small
    (hK : IsCompact K) (hF : ∀ p ∈ K, ContDiffAt ℝ 2 F p)
    (hT : ∀ p ∈ K, ContDiffAt ℝ 2 T p)
    (hκ : 0 < κ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hα : 0 ≤ α) (hμ : α ≤ μ) (hη : 0 < η) :
    ∀ᶠ J : ℕ in atTop, ∀ (j : ℕ) (p q Y : S → Pair) (i : S) (A : Pair →L[ℝ] Pair)
      (d d' : ℝ), segment ℝ p q ⊆ K → ‖q - p‖ ≤ δ κ J j →
      (∀ᶠ x in 𝓝 p, F x i = T x (x i)) → Y i = A (q i) →
      ‖A - T q‖ ≤ M * δ κ J j ^ 2 → 0 ≤ d → d' ≤ d + 1 →
      ‖q i - p i‖ ≤ δ κ J j * Real.exp (-α * d) → ‖p i‖ ≤ L * Real.exp (-μ * d) →
      ‖residual F p q Y i‖ ≤ η * δ κ J j * Real.exp (-α * d') := by
  obtain ⟨C,hC,hC'⟩ := compact_bounds hK hT
  let B := (C + C * L + M * (L + 1)) * Real.exp α
  have hB : 0 ≤ B := by unfold B; positivity
  filter_upwards [uniform_small hκ B hη] with J h j p q Y i A d d' hsub hpq he hY hA hd hd' hz hp
  have hsmall : B * δ κ J j ≤ η :=
    (mul_le_mul_of_nonneg_left (delta_antitone hκ.le (Nat.zero_le _)) hB).trans h
  refine (external_bound (fun x hx => hF x (hsub hx)) (fun x hx => hT x (hsub hx))
    (fun x hx => (hC' x (hsub hx)).1) (fun x hx => (hC' x (hsub hx)).2)
    hM hL hα hμ (delta_le_one hκ.le) hpq he hY hA hd hd' hz hp).trans ?_
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsmall (delta_pos ..).le) (Real.exp_pos _).le


end Kirchhoff.Cascade.Residual
