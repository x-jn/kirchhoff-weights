module

public import Kirchhoff.Cascade.Gaussian
public import Kirchhoff.Cascade.Trial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Residuals for the finite matching equations

A return sends the external pair `z` to `T (u,z) z`. Expanding the
transfer matrix before applying it to the vector preserves a factor of
the external amplitude. This factor permits division by the smaller
weight at the receiving node.
-/

noncomputable section

namespace Kirchhoff.Cascade.Residual

set_option linter.concreteInstances false

open Set Filter
open scoped Topology ContDiff

variable {U E V : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Linear matching datum at reference point `p`, for trial input `q`
and the output `Y` of its independently started finite-system arc. -/
def residual (F : U → V) (p q : U) (Y : V) : V :=
  Y - F p - fderiv ℝ F p (q - p)

/-- Norm of the derivative of the derivative, in the operator norm. -/
def secondNorm (F : U → V) (p : U) : ℝ := ‖fderiv ℝ (fderiv ℝ F) p‖

theorem secondNorm_nonneg (F : U → V) (p : U) : 0 ≤ secondNorm F p :=
  norm_nonneg (fderiv ℝ (fderiv ℝ F) p)

/-- Uniform constants for the ideal maps can be taken on a compact set
inside the domain of twice continuously differentiable section maps. -/
theorem compact_bounds {F : U → V} {s : Set U} (hs : IsCompact s)
    (hF : ∀ x ∈ s, ContDiffAt ℝ 2 F x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s,
      ‖fderiv ℝ F x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C := by
  have h₁ : ContinuousOn (fderiv ℝ F) s := fun x hx =>
    ((hF x hx).continuousAt_fderiv (by decide)).continuousWithinAt
  have h₂ : ContinuousOn (fderiv ℝ (fderiv ℝ F)) s := fun x hx =>
    (((hF x hx).fderiv_right (m := 1) (by decide)).continuousAt_fderiv
      (by decide)).continuousWithinAt
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuousOn h₁
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ F)) h₂
  refine ⟨max 0 (max A B), le_max_left .., fun x hx => ?_⟩
  exact ⟨(hA x hx).trans ((le_max_left ..).trans (le_max_right ..)),
    (hB x hx).trans ((le_max_right ..).trans (le_max_right ..))⟩

/-- Bound the Taylor remainder by applying the mean value inequality
first to the derivative and then to the map minus its linear part. -/
theorem quadratic {F : U → V} {p q : U} {B : ℝ}
    (hF : ∀ x ∈ segment ℝ p q, ContDiffAt ℝ 2 F x)
    (hB : ∀ x ∈ segment ℝ p q, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ B) :
    ‖residual F p q (F q)‖ ≤ B * ‖q - p‖ ^ 2 := by
  have hB₀ := (norm_nonneg (fderiv ℝ (fderiv ℝ F) p)).trans (hB p (left_mem_segment ..))
  have hF₁ : ∀ x ∈ segment ℝ p q, DifferentiableAt ℝ F x :=
    fun x hx => (hF x hx).differentiableAt (by decide)
  have hF₂ : ∀ x ∈ segment ℝ p q, DifferentiableAt ℝ (fderiv ℝ F) x :=
    fun x hx => ((hF x hx).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hdiff (x : U) (hx : x ∈ segment ℝ p q) :
      ‖fderiv ℝ F x - fderiv ℝ F p‖ ≤ B * ‖q - p‖ :=
    ((convex_segment p q).norm_image_sub_le_of_norm_fderiv_le
      hF₂ hB (left_mem_segment ..) hx).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hx) hB₀)
  rw [pow_two, ← mul_assoc]
  exact (convex_segment p q).norm_image_sub_le_of_norm_fderiv_le'
    hF₁ hdiff (left_mem_segment ..) (right_mem_segment ..)

/-- Internal residuals and central-flight residuals need no extra weights. -/
theorem internal {F : U → V} {p q : U} {Y : V} {δ B D : ℝ}
    (hF : ∀ x ∈ segment ℝ p q, ContDiffAt ℝ 2 F x)
    (hB : ∀ x ∈ segment ℝ p q, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ B)
    (hpq : ‖q - p‖ ≤ δ) (hY : ‖Y - F q‖ ≤ D * δ ^ 2) :
    ‖residual F p q Y‖ ≤ (B + D) * δ ^ 2 := by
  have hB₀ := (norm_nonneg (fderiv ℝ (fderiv ℝ F) p)).trans (hB p (left_mem_segment ..))
  have e : residual F p q Y = residual F p q (F q) + (Y - F q) := by
    unfold residual
    abel
  rw [e, add_mul]
  exact (norm_add_le ..).trans (add_le_add ((quadratic hF hB).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hpq 2) hB₀)) hY)

/-- Homogeneous output of the external pair. -/
def transfer (T : U × E → E →L[ℝ] V) (p : U × E) : V := T p p.2

theorem transfer_derivative {T : U × E → E →L[ℝ] V} {p : U × E}
    (hT : DifferentiableAt ℝ T p) (r : U × E) :
    fderiv ℝ (transfer T) p r = T p r.2 + fderiv ℝ T p r p.2 := by
  unfold transfer
  rw [fderiv_clm_apply hT differentiableAt_snd, fderiv_snd]
  rfl

/-- Exact decomposition keeping the increment in the external component
separate from the full input increment. -/
theorem transfer_identity {T : U × E → E →L[ℝ] V} {p : U × E}
    (hT : DifferentiableAt ℝ T p) (q : U × E) (S : E →L[ℝ] V) :
    residual (transfer T) p q (S q.2) =
      residual T p q (T q) p.2 + (T q - T p) (q.2 - p.2) + (S - T q) q.2 := by
  unfold residual
  rw [transfer_derivative hT]
  have subapp (f g : E →L[ℝ] V) (z : E) : (f-g) z = f z - g z := rfl
  simp only [transfer, Prod.snd_sub, subapp, map_sub]
  abel

/-- The external derivative in an internal direction is proportional
to the reference external amplitude. More generally the departure
from the direct linear transfer has this same small factor. -/
theorem transfer_derivative_error {T : U × E → E →L[ℝ] V}
    {p : U × E} (hT : DifferentiableAt ℝ T p) (r : U × E) :
    ‖fderiv ℝ (transfer T) p r - T p r.2‖ ≤ ‖fderiv ℝ T p‖ * ‖r‖ * ‖p.2‖ := by
  rw [transfer_derivative hT, add_sub_cancel_left]
  exact ((fderiv ℝ T p r).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((fderiv ℝ T p).le_opNorm _) (norm_nonneg _))

/-- Homogeneous remainder including the transfer error on a trial arc.
The trial matrix `S` need not depend differentiably on the trial. -/
theorem external {T : U × E → E →L[ℝ] V} {p q : U × E} {S : E →L[ℝ] V}
    {δ A B D : ℝ}
    (hT : ∀ x ∈ segment ℝ p q, ContDiffAt ℝ 2 T x)
    (hA : ∀ x ∈ segment ℝ p q, ‖fderiv ℝ T x‖ ≤ A)
    (hB : ∀ x ∈ segment ℝ p q, secondNorm T x ≤ B)
    (hpq : ‖q - p‖ ≤ δ) (hS : ‖S - T q‖ ≤ D * δ ^ 2) :
    ‖residual (transfer T) p q (S q.2)‖ ≤
      B * δ ^ 2 * ‖p.2‖ + A * δ * ‖q.2-p.2‖ + D * δ ^ 2 * ‖q.2‖ := by
  have hA₀ := (norm_nonneg (fderiv ℝ T p)).trans (hA p (left_mem_segment ..))
  have hB₀ := (secondNorm_nonneg T p).trans (hB p (left_mem_segment ..))
  have hT₁ : ∀ x ∈ segment ℝ p q, DifferentiableAt ℝ T x :=
    fun x hx => (hT x hx).differentiableAt (by decide)
  have hL : ‖T q - T p‖ ≤ A * δ :=
    ((convex_segment p q).norm_image_sub_le_of_norm_fderiv_le hT₁ hA
      (left_mem_segment ..) (right_mem_segment ..)).trans (mul_le_mul_of_nonneg_left hpq hA₀)
  have hQ : ‖residual T p q (T q)‖ ≤ B * δ ^ 2 :=
    (quadratic hT hB).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hpq 2) hB₀)
  have op {M : E →L[ℝ] V} {C : ℝ} (h : ‖M‖ ≤ C) (x : E) : ‖M x‖ ≤ C * ‖x‖ :=
    (M.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [transfer_identity (hT₁ _ (left_mem_segment ..))]
  exact (norm_add_le ..).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add (op hQ _) (op hL _))) (op hS _))

/-- Ideal external Taylor remainder, before the trial comparison. -/
theorem homogeneous {T : U × E → E →L[ℝ] V} {p q : U × E} {δ A B : ℝ}
    (hT : ∀ x ∈ segment ℝ p q, ContDiffAt ℝ 2 T x)
    (hA : ∀ x ∈ segment ℝ p q, ‖fderiv ℝ T x‖ ≤ A)
    (hB : ∀ x ∈ segment ℝ p q, secondNorm T x ≤ B)
    (hpq : ‖q - p‖ ≤ δ) :
    ‖residual (transfer T) p q (transfer T q)‖ ≤
      B * δ ^ 2 * ‖p.2‖ + A * δ * ‖q.2-p.2‖ := by
  simpa only [zero_mul, add_zero, transfer] using
    external (S := T q) (D := 0) hT hA hB hpq (by simp)

/-- Exponential weights at adjacent nodes are comparable independently
of the tail length. -/
theorem adjacent {α d d' : ℝ} (hα : 0 ≤ α) (hd : d' ≤ d + 1) :
    Real.exp (-α * d) ≤ Real.exp α * Real.exp (-α * d') := by
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hd hα]

/-- Weighted output estimate, with the weight evaluated at the receiving node. -/
theorem weighted_external {T : U × E → E →L[ℝ] V} {p q : U × E}
    {S : E →L[ℝ] V} {δ A B D R μ α d d' : ℝ}
    (hT : ∀ x ∈ segment ℝ p q, ContDiffAt ℝ 2 T x)
    (hA : ∀ x ∈ segment ℝ p q, ‖fderiv ℝ T x‖ ≤ A)
    (hB : ∀ x ∈ segment ℝ p q, secondNorm T x ≤ B)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hS : ‖S - T q‖ ≤ D * δ ^ 2)
    (hα : 0 ≤ α) (hμ : α ≤ μ) (hd : 0 ≤ d) (hadj : d' ≤ d + 1)
    (hδ : δ ≤ 1) (hu : ‖q.1 - p.1‖ ≤ δ)
    (hz : ‖q.2 - p.2‖ ≤ δ * Real.exp (-α * d))
    (hp : ‖p.2‖ ≤ R * Real.exp (-μ * d)) :
    ‖residual (transfer T) p q (S q.2)‖ ≤
      (A + B * R + D * (R + 1)) * Real.exp α * δ ^ 2 * Real.exp (-α * d') := by
  have hA₀ := (norm_nonneg (fderiv ℝ T p)).trans (hA p (left_mem_segment ..))
  have hB₀ := (secondNorm_nonneg T p).trans (hB p (left_mem_segment ..))
  have hδ₀ := (norm_nonneg _).trans hu
  have hw : Real.exp (-α * d) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) hd)
  have hpq : ‖q - p‖ ≤ δ := by
    rw [Prod.norm_def]
    exact max_le hu (hz.trans (mul_le_of_le_one_right hδ₀ hw))
  have hp' : ‖p.2‖ ≤ R * Real.exp (-α * d) :=
    hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hμ) hd)) hR)
  have hq : ‖q.2‖ ≤ (R + 1) * Real.exp (-α * d) := by
    rw [add_mul, one_mul]
    calc
      ‖q.2‖ = ‖p.2 + (q.2 - p.2)‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le ..).trans
        (add_le_add hp' (hz.trans (mul_le_of_le_one_left (Real.exp_pos _).le hδ)))
  refine (external hT hA hB hpq hS).trans ?_
  calc
    _ ≤ B * δ ^ 2 * (R * Real.exp (-α * d)) +
        A * δ * (δ * Real.exp (-α * d)) +
        D * δ ^ 2 * ((R + 1) * Real.exp (-α * d)) := by gcongr
    _ = (A + B * R + D * (R + 1)) * δ ^ 2 * Real.exp (-α * d) := by ring
    _ ≤ (A + B * R + D * (R + 1)) * δ ^ 2 *
        (Real.exp α * Real.exp (-α * d')) :=
      mul_le_mul_of_nonneg_left (adjacent hα hadj) (by positivity)
    _ = _ := by ring

omit [NormedSpace ℝ V] in
/-- Division by the receiving weight leaves one factor of the small
parameter. The same formula works internally with `w = 1`. -/
theorem normalize {r : V} {C ε w : ℝ} (hε : 0 < ε) (hw : 0 < w)
    (hr : ‖r‖ ≤ C * ε ^ 2 * w) :
    ‖r‖ / (ε * w) ≤ C * ε := by
  rw [div_le_iff₀ (mul_pos hε hw)]
  exact hr.trans_eq (by ring)

/-- The two bounds generated by a single compact family of section maps.
They do not depend on how many times those maps are composed in a trial. -/
theorem compact_residuals {F : U × E → V} {T : U × E → E →L[ℝ] V}
    {s : Set (U × E)} (hs : IsCompact s)
    (hF : ∀ x ∈ s, ContDiffAt ℝ 2 F x)
    (hT : ∀ x ∈ s, ContDiffAt ℝ 2 T x)
    {D L α μ : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L) (hα : 0 ≤ α) (hμ : α ≤ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p q : U × E) (Y : V) (S : E →L[ℝ] V) (ε d d' : ℝ),
      segment ℝ p q ⊆ s → 0 < ε → ε ≤ 1 → 0 ≤ d → d' ≤ d + 1 →
      ‖q.1 - p.1‖ ≤ ε → ‖q.2 - p.2‖ ≤ ε * Real.exp (-α * d) →
      ‖p.2‖ ≤ L * Real.exp (-μ * d) →
      ‖Y - F q‖ ≤ D * ε ^ 2 → ‖S - T q‖ ≤ D * ε ^ 2 →
      ‖residual F p q Y‖ / ε ≤ C * ε ∧
      ‖residual (transfer T) p q (S q.2)‖ / (ε * Real.exp (-α * d')) ≤ C * ε := by
  obtain ⟨B,hB,hBF⟩ := compact_bounds hs hF
  obtain ⟨A,hA,hAT⟩ := compact_bounds hs hT
  let C := (A + A * L + D * (L + 1)) * Real.exp α
  refine ⟨max (B + D) C, le_max_of_le_left (by positivity), ?_⟩
  intro p q Y S ε d d' hsub hε hε' hd hd' hu hz hp hY hS
  constructor
  · have hw : Real.exp (-α * d) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) hd)
    have hpq : ‖q - p‖ ≤ ε := by
      rw [Prod.norm_def]
      exact max_le hu (hz.trans (mul_le_of_le_one_right hε.le hw))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) hε.le)
    rw [div_le_iff₀ hε, mul_assoc, ← pow_two]
    exact internal (fun x hx => hF x (hsub hx)) (fun x hx => (hBF x (hsub hx)).2) hpq hY
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hε.le)
    exact normalize hε (Real.exp_pos _) (weighted_external (fun x hx => hT x (hsub hx))
      (fun x hx => (hAT x (hsub hx)).1) (fun x hx => (hAT x (hsub hx)).2)
      hD hL hS hα hμ hd hd' hε' hu hz hp)

section Endpoints

omit [NormedSpace ℝ V] [NormedSpace ℝ E]
variable {κ μ α L : ℝ} {J j i k l : ℕ}

theorem delta_antitone (hκ : 0 ≤ κ) (hij : i ≤ j) : δ κ J j ≤ δ κ J i := by
  rw [δ, δ, Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left
    (add_le_add le_rfl (Nat.cast_le.mpr hij)) (neg_nonpos.mpr hκ)

theorem delta_le_one (hκ : 0 ≤ κ) : δ κ J j ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) (by positivity))

/-- A half-stay of at least `H J k` turns exponential convergence
at rate `lam` into a square of the internal size, uniformly in `k`. -/
theorem exp_le_delta_sq [Growth] {lam n : ℝ} (hlam : 0 ≤ lam) (hJ : 2 * κ ≤ lam * J)
    (hn : H J k ≤ n) :
    Real.exp (-lam * n) ≤ δ κ J k ^ 2 := by
  have hX : 2 * κ ≤ lam * ((J : ℝ) + k) :=
    hJ.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hlam)
  have hX₀ : 0 ≤ (J : ℝ) + k := by positivity
  have h₁ := mul_le_mul_of_nonneg_right hX hX₀
  have h₂ := mul_le_mul_of_nonneg_left ((Gaussian.H_sq_le J k).trans hn) hlam
  rw [δ, pow_two, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- The data at a shared middle are compared with the common marked
value `z`. The smaller denominator is used even across generations. -/
theorem normalized_join [Growth] {x y z : V} {n : ℝ} (hκ : 0 ≤ κ) (hμ : 0 ≤ μ)
    (hL : 0 ≤ L) (hJ : 2 * κ ≤ μ * J)
    (hik : i ≤ k) (hjk : j ≤ k) (hn : H J k ≤ n)
    (hx : ‖x - z‖ ≤ L * Real.exp (-μ * n))
    (hy : ‖y - z‖ ≤ L * Real.exp (-μ * n)) :
    ‖x - y‖ / min (δ κ J i) (δ κ J j) ≤ 2 * L * δ κ J 0 := by
  have h₀ := Gaussian.delta_pos κ J k
  have h₁ := delta_antitone (J := J) hκ (Nat.zero_le k)
  have h₂ : δ κ J k ≤ min (δ κ J i) (δ κ J j) :=
    le_min (delta_antitone hκ hik) (delta_antitone hκ hjk)
  rw [div_le_iff₀ (lt_of_lt_of_le h₀ h₂)]
  calc
    ‖x - y‖ ≤ ‖x - z‖ + ‖y - z‖ := by
      simpa [dist_eq_norm, norm_sub_rev y z] using dist_triangle x z y
    _ ≤ L * Real.exp (-μ * n) + L * Real.exp (-μ * n) := add_le_add hx hy
    _ = 2 * L * Real.exp (-μ * n) := by ring
    _ ≤ 2 * L * δ κ J k ^ 2 :=
      mul_le_mul_of_nonneg_left (exp_le_delta_sq hμ hJ hn) (by positivity)
    _ = 2 * L * δ κ J k * δ κ J k := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity))
      h₂ h₀.le (by have := h₀.trans_le h₁; positivity)

/-- The projection can be any contraction, including either perpendicular
projection onto the complement of a chosen boundary line. -/
theorem normalized_endpoint [Growth] {z : V} {P : V → E} {n : ℝ}
    (hκ : 0 ≤ κ) (hμα : α ≤ μ) (hL : 0 ≤ L)
    (hJ : 2 * κ ≤ (μ - α) * J) (hjk : j ≤ k) (hn : H J k ≤ n)
    (hz : ‖z‖ ≤ L * Real.exp (-μ * n)) (hP : ‖P z‖ ≤ ‖z‖) :
    ‖P z‖ / (δ κ J j * Real.exp (-α * n)) ≤ L * δ κ J 0 := by
  have h₀ := Gaussian.delta_pos κ J k
  have h₁ := delta_antitone (J := J) hκ (Nat.zero_le k)
  have h₂ := delta_antitone (J := J) hκ hjk
  have h₃ : Real.exp (-(μ - α) * n) ≤ δ κ J 0 * δ κ J j := by
    refine (exp_le_delta_sq (sub_nonneg.mpr hμα) hJ hn).trans ?_
    rw [pow_two]
    exact mul_le_mul h₁ h₂ h₀.le (h₀.le.trans h₁)
  rw [div_le_iff₀ (mul_pos (Gaussian.delta_pos ..) (Real.exp_pos _))]
  refine (hP.trans hz).trans ?_
  calc
    _ = L * (Real.exp (-(μ - α) * n) * Real.exp (-α * n)) := by
      rw [← Real.exp_add]
      congr 2
      ring
    _ ≤ L * (δ κ J 0 * δ κ J j * Real.exp (-α * n)) := by gcongr
    _ = _ := by ring

end Endpoints

section TrialBounds

omit [NormedSpace ℝ E] [NormedSpace ℝ V]
open Trial

variable {N J : ℕ} {w : ℕ → ℕ} {κ μ α L : ℝ}

/-- A reference must approach the common internal mark, or zero in an
external slot, at the hyperbolic rate. Only reference data occur here. -/
def ReferenceDecay (D : Data N w E) (μ L : ℝ) : Prop :=
  ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) → i.val ≠ omitted s →
    ‖(if i.val = Trial.internal s then D.marked (chart s) else 0) - D.ref s i‖ ≤
      L * Real.exp (-μ * w (chart s))

theorem gen_le_chart (s : Node N w) : gen s ≤ chart s / 4 := by
  unfold gen chart
  split <;> omega

/-- The faster-decaying data are bounded by the external denominator,
which is also sufficient in internal slots. -/
theorem endpoint_bounds [Growth] {D : Data N w E} (hκ : 0 ≤ κ) (hL : 0 ≤ L)
    (hα : 0 ≤ D.α) (hμα : D.α ≤ μ) (hJ : 2 * κ ≤ (μ - D.α) * J)
    (hsmall : L * δ κ J 0 ≤ 1)
    (hδ : D.δ = δ κ J) (hw : ∀ m, H J (m / 4) ≤ (w m : ℝ))
    (href : ReferenceDecay D μ L) : D.EndpointBounds := by
  intro s hs i hi ho
  have h := normalized_endpoint (P := id) hκ hμα hL hJ
    (gen_le_chart s) (hw (chart s)) (href s hs i hi ho) le_rfl
  have h' := (div_le_iff₀ (mul_pos (Gaussian.delta_pos ..) (Real.exp_pos _))).mp
    (h.trans hsmall)
  rw [one_mul] at h'
  rw [Data.scale, hδ, depth_endpoint hs]
  refine h'.trans ?_
  split
  · exact mul_le_of_le_one_right (Gaussian.delta_pos ..).le
      (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (by positivity)))
  · exact le_rfl

/-- The largest internal weight occurs at generation zero. -/
theorem delta_zero_tendsto (hκ : 0 < κ) :
    Tendsto (fun J : ℕ => δ κ J 0) atTop (𝓝 0) := by
  simpa [δ, Function.comp_def] using
    Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hκ))

theorem uniform_small (hκ : 0 < κ) (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, L * δ κ J 0 ≤ ε := by
  have h := (delta_zero_tendsto hκ).const_mul L
  rw [mul_zero] at h
  exact h.eventually_le_const hε

/-- Nonemptiness for all large `J`, with the cutoff chosen before the
truncation, the waiting counts, and the trial table. -/
theorem eventual_seed [Growth] (hκ : 0 < κ) (hL : 0 ≤ L)
    (hα : 0 ≤ α) (hμα : α < μ) :
    ∀ᶠ J : ℕ in atTop, ∀ (N : ℕ) (w : ℕ → ℕ) (D : Data N w E),
      D.α = α → D.δ = δ κ J → D.R = R α J →
      0 ≤ D.C → (∀ j i, 0 ≤ D.ρ j i) →
      (∀ m, H J (m / 4) ≤ (w m : ℝ)) →
      ReferenceDecay D μ L → D.seed ∈ D.box := by
  have hlim : Tendsto (fun J : ℕ => (μ - α) * J) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hμα)
  filter_upwards [uniform_small hκ L zero_lt_one, hlim.eventually (eventually_ge_atTop (2*κ))]
    with J hsmall hJ N w D ha hd hr hc hp hw href
  subst α
  apply D.seed_mem _ _ hc hp (endpoint_bounds hκ.le hL hα hμα.le hJ hsmall hd hw href)
  · rw [hd]
    exact fun _ => (Gaussian.delta_pos ..).le
  · rw [hr]
    exact fun _ => (Gaussian.radius_pos ..).le

end TrialBounds

section TrialEndpoints

omit [NormedSpace ℝ E] [NormedSpace ℝ V]
open Trial
variable {N J : ℕ} {w : ℕ → ℕ} {κ μ α L : ℝ} {D : Data N w E}

/-- At a join the two different sections have exactly the same marked
internal label. No such identification is made for the external labels. -/
theorem trial_join [Growth] {s t : Node N w} {i : Mode N}
    (hκ : 0 ≤ κ) (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hJ : 2 * κ ≤ μ * J)
    (hδ : D.δ = δ κ J) (hw : ∀ m, H J (m / 4) ≤ (w m : ℝ))
    (href : ReferenceDecay D μ L)
    (h : Join s t) (hi : i.val = Trial.internal s) :
    ‖D.ref s i - D.ref t i‖ / min (D.scale s i) (D.scale t i) ≤
      2 * L * δ κ J 0 := by
  have hi' : i.val = Trial.internal t := by rw [hi, Trial.internal, Trial.internal, h.chart_eq]
  have hs := href s (Or.inr h.2.1) i (hi.symm ▸ internal_active s)
    (by rw [hi]; exact internal_ne_omitted s)
  have ht := href t (Or.inl h.2.2) i (hi'.symm ▸ internal_active t)
    (by rw [hi']; exact internal_ne_omitted t)
  rw [ite_eq_left hi, h.chart_eq, norm_sub_rev] at hs
  rw [ite_eq_left hi', norm_sub_rev] at ht
  rw [Data.scale, Data.scale, ite_eq_left hi, ite_eq_left hi', hδ]
  exact normalized_join hκ hμ hL hJ (h.chart_eq ▸ gen_le_chart s) (gen_le_chart t)
    (hw (chart t)) hs ht

/-- The estimate for an endpoint is uniform whether the mode is being
introduced or removed, and applies also at a global endpoint. -/
theorem trial_projection [Growth] {s : Node N w} {i : Mode N} {P : E → V}
    (hκ : 0 ≤ κ) (hμα : D.α ≤ μ) (hL : 0 ≤ L)
    (hJ : 2 * κ ≤ (μ - D.α) * J)
    (hδ : D.δ = δ κ J) (hw : ∀ m, H J (m / 4) ≤ (w m : ℝ))
    (href : ReferenceDecay D μ L) (hs : Endpoint s)
    (hi : i.val ∈ activeAt (edge s)) (he : i.val ∉ supportAt (chart s))
    (hP : ‖P (D.ref s i)‖ ≤ ‖D.ref s i‖) :
    ‖P (D.ref s i)‖ / D.scale s i ≤ L * δ κ J 0 := by
  rw [support_chart, Finset.mem_insert, Finset.mem_singleton, not_or] at he
  have hz := href s hs i hi he.1
  rw [ite_eq_right he.2, zero_sub, norm_neg] at hz
  rw [Data.scale, ite_eq_right he.2, depth_endpoint hs, hδ]
  exact normalized_endpoint hκ hμα hL hJ (gen_le_chart s) (hw (chart s)) hz hP

theorem next_generation [Growth] {j : ℕ} (hJ : 3 ≤ J) :
    H J (j + 1) ≤ 2 * H J j := Gaussian.H_next hJ

/-- The corrected external endpoint is bounded by twice the square of
the passive radius. This leaves room for propagation through the band
and through both remote regions. -/
theorem corrected_external [Growth] {s : Node N w} {i : Mode N} {y : E}
    (hJ : 3 ≤ J) (hκ : 0 ≤ κ) (hα : 0 ≤ D.α)
    (hδ : D.δ = δ κ J) (hw : ∀ m, H J (m / 4) ≤ (w m : ℝ))
    (href : D.EndpointBounds) (hs : Endpoint s)
    (hi : i.val ∈ activeAt (edge s)) (he : i.val ∉ supportAt (chart s))
    (hy : ‖y - D.ref s i‖ ≤ D.scale s i) :
    ‖y‖ ≤ 2 * Real.exp (-D.α * H J i.val.1 / 2) := by
  rw [support_chart, Finset.mem_insert, Finset.mem_singleton, not_or] at he
  have hz := href s hs i hi he.1
  rw [ite_eq_right he.2, zero_sub, norm_neg] at hz
  have hindex : i.val.1 ≤ gen s + 1 := by
    unfold gen
    rcases mem_active_generation hi with h | h <;> omega
  have hH : H J i.val.1 ≤ 2 * (depth s : ℝ) := by
    rw [depth_endpoint hs]
    exact (Gaussian.H_mono J hindex).trans ((next_generation hJ).trans
      (mul_le_mul_of_nonneg_left
        ((Gaussian.H_mono J (gen_le_chart s)).trans (hw (chart s))) (by norm_num)))
  calc
    ‖y‖ = ‖y - D.ref s i + D.ref s i‖ := by rw [sub_add_cancel]
    _ ≤ D.scale s i + D.scale s i := (norm_add_le ..).trans (add_le_add hy hz)
    _ = 2 * (δ κ J (gen s) * Real.exp (-D.α * depth s)) := by
      rw [Data.scale, ite_eq_right he.2, hδ, two_mul]
    _ ≤ 2 * Real.exp (-D.α * depth s) := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Real.exp_pos _).le (delta_le_one hκ)) (by norm_num)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hH hα]

theorem corrected_external_radius [Growth] {s : Node N w} {i : Mode N} {y : E}
    (hJ : 3 ≤ J) (hκ : 0 ≤ κ) (hα : 0 ≤ D.α)
    (hδ : D.δ = δ κ J) (hw : ∀ m, H J (m / 4) ≤ (w m : ℝ))
    (href : D.EndpointBounds) (hs : Endpoint s)
    (hi : i.val ∈ activeAt (edge s)) (he : i.val ∉ supportAt (chart s))
    (hy : ‖y - D.ref s i‖ ≤ D.scale s i) :
    ‖y‖ ≤ 2 * R D.α J i.val.1 ^ 2 := by
  rw [R, pow_two, ← Real.exp_add]
  exact (corrected_external hJ hκ hα hδ hw href hs hi he hy).trans_eq
    (by congr 2; ring)

end TrialEndpoints

section TrialReturns

open Trial
variable {N J : ℕ} {w : ℕ → ℕ} {κ μ α L M : ℝ}

/-- The two cuts on either side of the central flight both have depth
zero. Along each half-stay the depth changes by exactly one. -/
theorem step_depth {s t : Node N w} (h : Step s t) :
    (depth t = depth s + 1 ∨ depth s = depth t + 1 ∨
      depth s = 0 ∧ depth t = 0) ∧
    (chart s ≠ chart t → depth s = 0 ∧ depth t = 0) := by
  unfold chart depth
  rw [← h.1, h.2]
  split_ifs <;> omega

theorem receiving_depth {s t : Node N w} (h : Step s t) :
    (depth t : ℝ) ≤ (depth s : ℝ) + 1 := by
  have := (step_depth h).1
  exact_mod_cast (show depth t ≤ depth s + 1 by omega)

/-- Extract the internal and external coordinates from a trial table. -/
def pair (x : Table N w E) (s : Node N w) (i k : Mode N) : E × E :=
  (x s i, x s k)

omit [NormedSpace ℝ E] in
theorem pair_bounds {D : Data N w E} {x : Table N w E} {s : Node N w} {i k : Mode N}
    (hx : x ∈ D.box) (hi : i.val = Trial.internal s)
    (hk : k.val ∈ activeAt (edge s)) (he : k.val ∉ supportAt (chart s)) :
    ‖(pair x s i k).1 - (pair D.ref s i k).1‖ ≤ D.δ (gen s) ∧
    ‖(pair x s i k).2 - (pair D.ref s i k).2‖ ≤
      D.δ (gen s) * Real.exp (-D.α * depth s) := by
  rw [support_chart, Finset.mem_insert, Finset.mem_singleton, not_or] at he
  have h₁ := D.active hx s i (hi.symm ▸ internal_active s)
    (by rw [hi]; exact internal_ne_omitted s)
  have h₂ := D.active hx s k hk he.1
  rw [Data.scale, ite_eq_left hi] at h₁
  rw [Data.scale, ite_eq_right he.2] at h₂
  exact ⟨h₁, h₂⟩

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem scale_le {D : Data N w E} (hα : 0 ≤ D.α)
    (hδ : ∀ j, 0 ≤ D.δ j) (s : Node N w) (i : Mode N) :
    D.scale s i ≤ D.δ (gen s) := by
  rw [Data.scale]
  split
  · exact le_rfl
  · exact mul_le_of_le_one_right (hδ _)
      (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (by positivity)))

omit [NormedSpace ℝ E] in
theorem active_box_bound {D : Data N w E} {x : Table N w E} {s : Node N w} {i : Mode N}
    (hx : x ∈ D.box) (hα : 0 ≤ D.α) (hδ : ∀ j, 0 ≤ D.δ j)
    (hi : i.val ∈ activeAt (edge s)) (ho : i.val ≠ omitted s) :
    ‖x s i - D.ref s i‖ ≤ D.δ (gen s) :=
  (D.active hx s i hi ho).trans (scale_le hα hδ s i)

/-- On actual trial nodes, both residuals of each return are uniformly
small in their respective output scales. The quantifiers over the
truncation and both node indices come after the threshold for `J`. -/
theorem return_small {F : E × E → V} {T : E × E → E →L[ℝ] V}
    {K : Set (E × E)} (hK : IsCompact K)
    (hF : ∀ x ∈ K, ContDiffAt ℝ 2 F x)
    (hT : ∀ x ∈ K, ContDiffAt ℝ 2 T x)
    (hκ : 0 < κ) (hM : 0 ≤ M) (hL : 0 ≤ L) (hα : 0 ≤ α) (hμ : α ≤ μ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ J : ℕ in atTop, ∀ (N : ℕ) (w : ℕ → ℕ) (D : Data N w E)
      (x : Table N w E) (s t : Node N w) (i k : Mode N) (Y : V) (S : E →L[ℝ] V),
      D.δ = δ κ J → D.α = α → x ∈ D.box → Step s t → chart s = chart t →
      i.val = Trial.internal s → k.val ∈ activeAt (edge s) → k.val ∉ supportAt (chart s) →
      let p := pair D.ref s i k
      let q := pair x s i k
      segment ℝ p q ⊆ K →
      ‖p.2‖ ≤ L * Real.exp (-μ * depth s) →
      ‖Y - F q‖ ≤ M * D.δ (gen s) ^ 2 → ‖S - T q‖ ≤ M * D.δ (gen s) ^ 2 →
      ‖residual F p q Y‖ / D.scale t i ≤ η ∧
      ‖residual (transfer T) p q (S q.2)‖ / D.scale t k ≤ η := by
  obtain ⟨C,hC,h⟩ := compact_residuals hK hF hT hM hL hα hμ
  filter_upwards [uniform_small hκ C hη] with J hsmall N w D x s t i k Y S hδ ha hx
    hstep hchart hi hk he
  intro p q hsub hp hY hS
  subst α
  have hδ₀ : 0 < D.δ (gen s) := by rw [hδ]; exact Gaussian.delta_pos ..
  have hδ₁ : D.δ (gen s) ≤ 1 := by rw [hδ]; exact delta_le_one hκ.le
  obtain ⟨hu, hz⟩ := pair_bounds hx hi hk he
  obtain ⟨ha,hb⟩ := h p q Y S (D.δ (gen s)) (depth s) (depth t)
    hsub hδ₀ hδ₁ (by positivity) (receiving_depth hstep) hu hz hp hY hS
  have hsmall' : C * D.δ (gen s) ≤ η := by
    rw [hδ]
    exact (mul_le_mul_of_nonneg_left
      (delta_antitone hκ.le (Nat.zero_le _)) hC).trans hsmall
  have hin : Trial.internal s = Trial.internal t := by rw [Trial.internal, Trial.internal, hchart]
  rw [support_chart, Finset.mem_insert, Finset.mem_singleton, not_or] at he
  have he' : k.val ≠ Trial.internal t := hin ▸ he.2
  have hg : gen s = gen t := by rw [gen, gen, hstep.1]
  rw [Data.scale, Data.scale, ite_eq_left (hi.trans hin), ite_eq_right he', ← hg]
  exact ⟨ha.trans hsmall', hb.trans hsmall'⟩

/-- No exponential factor is lost on internal rows or on a central
flight. This version applies also to the planar section. -/
theorem ordinary_small {F : U → V} {K : Set U} (hK : IsCompact K)
    (hF : ∀ x ∈ K, ContDiffAt ℝ 2 F x) (hκ : 0 < κ) (hM : 0 ≤ M)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ J : ℕ in atTop, ∀ (j : ℕ) (p q : U) (Y : V),
      segment ℝ p q ⊆ K → ‖q - p‖ ≤ δ κ J j →
      ‖Y - F q‖ ≤ M * δ κ J j ^ 2 →
      ‖residual F p q Y‖ / δ κ J j ≤ η := by
  obtain ⟨B,hB,hB'⟩ := compact_bounds hK hF
  filter_upwards [uniform_small hκ (B+M) hη] with J hsmall j p q Y hsub hpq hY
  rw [div_le_iff₀ (Gaussian.delta_pos ..)]
  refine (internal (fun x hx => hF x (hsub hx))
    (fun x hx => (hB' x (hsub hx)).2) hpq hY).trans ?_
  rw [pow_two, ← mul_assoc]
  have h := mul_le_mul_of_nonneg_left (delta_antitone (J := J) hκ.le (Nat.zero_le j))
    (add_nonneg hB hM)
  exact mul_le_mul_of_nonneg_right (h.trans hsmall) (Gaussian.delta_pos ..).le

end TrialReturns

section UniformBoundary

omit [NormedSpace ℝ E] [NormedSpace ℝ V]
open Trial
variable {κ μ α L M : ℝ}

/-- Scalar projection along a Euclidean unit normal, estimated in the
coordinate maximum norm used by the finite system. -/
theorem scalar_projection {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (z : ℝ × ℝ) :
    ‖a * z.1 + b * z.2‖ ≤ 2 * ‖z‖ := by
  have ha : ‖a‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [sq_nonneg b]
  have hb : ‖b‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [sq_nonneg a]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_mul, two_mul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg z.1) ha).trans (norm_fst_le _))
    ((mul_le_of_le_one_left (norm_nonneg z.2) hb).trans (norm_snd_le _))

/-- For every tolerance, the same threshold controls all internal jumps
and all external boundary data. The choice of a line is allowed to
vary with the trial. Only its projection bound is used here. -/
theorem boundaries_small [Growth] (hκ : 0 < κ) (hL : 0 ≤ L) (hα : 0 ≤ α)
    (hμα : α < μ) (hM : 0 ≤ M) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ J : ℕ in atTop, ∀ (N : ℕ) (w : ℕ → ℕ) (D : Data N w E),
      D.α = α → D.δ = δ κ J → (∀ m, H J (m/4) ≤ (w m : ℝ)) →
      ReferenceDecay D μ L →
      (∀ (s t : Node N w) (i : Mode N), Join s t → i.val = Trial.internal s →
        ‖D.ref s i - D.ref t i‖ / min (D.scale s i) (D.scale t i) ≤ η) ∧
      (∀ (s : Node N w) (i : Mode N) (P : E → V), Endpoint s →
        i.val ∈ activeAt (edge s) → i.val ∉ supportAt (chart s) →
        ‖P (D.ref s i)‖ ≤ M * ‖D.ref s i‖ →
        ‖P (D.ref s i)‖ / D.scale s i ≤ η) := by
  have hlim : Tendsto (fun J : ℕ => (μ - α) * J) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hμα)
  filter_upwards [uniform_small hκ (2*L) hη, uniform_small hκ (M*L) hη,
    hlim.eventually (eventually_ge_atTop (2*κ))] with J hj hp hJ N w D ha hd hw href
  subst α
  constructor
  · intro s t i h hi
    have hJ' := hJ.trans (mul_le_mul_of_nonneg_right (sub_le_self μ hα)
      (Nat.cast_nonneg J))
    exact (trial_join hκ.le (hα.trans hμα.le) hL hJ' hd hw href h hi).trans hj
  · intro s i P hs hi he hP
    have h₀ := trial_projection (P := id) hκ.le hμα.le hL hJ hd hw href hs hi he le_rfl
    have hsc : 0 ≤ D.scale s i := by
      rw [Data.scale, hd]
      split
      · exact (Gaussian.delta_pos ..).le
      · exact mul_nonneg (Gaussian.delta_pos ..).le (Real.exp_pos _).le
    calc
      _ ≤ M * ‖D.ref s i‖ / D.scale s i := div_le_div_of_nonneg_right hP hsc
      _ = M * (‖D.ref s i‖ / D.scale s i) := mul_div_assoc ..
      _ ≤ M * (L * δ κ J 0) := mul_le_mul_of_nonneg_left h₀ hM
      _ ≤ η := by rw [← mul_assoc]; exact hp

end UniformBoundary

end Kirchhoff.Cascade.Residual
