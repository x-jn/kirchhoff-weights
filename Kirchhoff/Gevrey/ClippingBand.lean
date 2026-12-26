module

public import Kirchhoff.Gevrey.ClippingLipschitz

@[expose] public section

/-!
# A continuous passive band with one retained endpoint

Orient all factors from the outer end toward the inner switch. The weight
at each intermediate node is the reciprocal of the divisor on the
remaining suffix. The physical transfer law holds up to the last step and
also across that step whenever the full row passes the clipping test.
-/

noncomputable section

namespace Kirchhoff.Cascade.Clipping

open Directions Products BandTransport
open scoped RealInnerProductSpace InnerProduct

variable {F G : ℕ → Op} {g d : ℕ → ℝ} {b K : ℝ} {n k : ℕ} {e x : Plane}

/-- The normalized transfer after `n` steps from the outer node. -/
def block (F : ℕ → Op) (g : ℕ → ℝ) (n : ℕ) : Op := segment (scaled F g) 0 n

def ratio (g : ℕ → ℝ) (n k : ℕ) : ℝ := divisor g 0 k / divisor g 0 n

def transport (F : ℕ → Op) (g : ℕ → ℝ) (n k : ℕ) : Op := ratio g n k • block F g k

/-- The value propagated up to and including the last step, before the
inner switch endpoint is retained. -/
def path (b : ℝ) (F : ℕ → Op) (g : ℕ → ℝ) (n : ℕ) (e x : Plane) (k : ℕ) : Plane :=
  ⟪e, x⟫ • transport F g n k (z b (block F g n) e)

/-- Passive values for `0 ≤ k ≤ n`. In particular an empty band needs no
passive adjustment. -/
def fill (b : ℝ) (F : ℕ → Op) (g : ℕ → ℝ) (n : ℕ) (e x : Plane) (k : ℕ) : Plane :=
  if k = n then x else path b F g n e x k

@[simp] theorem block_zero (F : ℕ → Op) (g : ℕ → ℝ) : block F g 0 = 1 := rfl

theorem block_eq (F : ℕ → Op) (g : ℕ → ℝ) (n : ℕ) :
    block F g n = (divisor g 0 n)⁻¹ • segment F 0 n := segment_scaled _ _ _ _

theorem ratio_bounds (hg : ∀ j, 1 ≤ g j) (hk : k ≤ n) : ratio g n k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (divisor_pos hg _ _).le (divisor_pos hg _ _).le,
    (div_le_one (divisor_pos hg _ _)).mpr ((divisor_prefix hg).2 k hk)⟩

theorem ratio_suffix (hg : ∀ j, 1 ≤ g j) (hk : k ≤ n) :
    ratio g n k = (divisor g k (n-k))⁻¹ := by
  have hm : divisor g 0 n = divisor g k (n-k) * divisor g 0 k := by
    simp only [Arcs.divisor_segment]
    simpa only [Nat.add_sub_of_le hk, Nat.zero_add] using segment_add g 0 k (n-k)
  rw [ratio, hm, div_eq_mul_inv, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ (divisor_pos hg 0 k).ne', one_mul]

theorem transport_eq (hg : ∀ j, 1 ≤ g j) (F : ℕ → Op) (n k : ℕ) :
    transport F g n k = (divisor g 0 n)⁻¹ • segment F 0 k := by
  rw [transport, block_eq, smul_smul, ratio, div_eq_mul_inv, mul_comm (divisor g 0 k),
    mul_assoc, mul_inv_cancel₀ (divisor_pos hg 0 k).ne', mul_one]

theorem transport_bound (hg : ∀ j, 1 ≤ g j) (hk : k ≤ n) (hp : ‖block F g k‖ ≤ K) :
    ‖transport F g n k‖ ≤ K := by
  have h := ratio_bounds hg hk
  rw [transport, norm_smul, Real.norm_of_nonneg h.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) h.2).trans hp

theorem projection_bound (he : ‖e‖ = 1) (x : Plane) : ‖⟪e, x⟫‖ ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs, he, one_mul] using abs_real_inner_le_norm e x

theorem path_bound (hb : 0 < b) (he : ‖e‖ = 1) (hg : ∀ j, 1 ≤ g j) (hk : k ≤ n)
    (hp : ‖block F g k‖ ≤ K) (x : Plane) :
    ‖path b F g n e x k‖ ≤ K / b * ‖x‖ := by
  rw [path, norm_smul, mul_comm, div_eq_mul_inv]
  refine mul_le_mul ?_ (projection_bound he x) (norm_nonneg _) (by
    have := (norm_nonneg _).trans hp
    positivity)
  exact ((transport F g n k).le_opNorm _).trans
    (mul_le_mul (transport_bound hg hk hp) (norm_z hb _ _) (norm_nonneg _)
      ((norm_nonneg _).trans hp))

@[simp] theorem fill_end (b : ℝ) (F : ℕ → Op) (g : ℕ → ℝ) (n : ℕ) (e x : Plane) :
    fill b F g n e x n = x := ite_eq_left rfl

theorem fill_of_lt (hk : k < n) (b : ℝ) (F : ℕ → Op) (g : ℕ → ℝ) (e x : Plane) :
    fill b F g n e x k = path b F g n e x k := ite_eq_right hk.ne

theorem fill_bound (hb : 0 < b) (hbK : b ≤ K) (he : ‖e‖ = 1) (hg : ∀ j, 1 ≤ g j)
    (hk : k ≤ n) (hp : ‖block F g k‖ ≤ K) (x : Plane) :
    ‖fill b F g n e x k‖ ≤ K / b * ‖x‖ := by
  rcases hk.eq_or_lt with rfl | h
  · rw [fill_end]
    exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hb).mpr hbK)
  · rw [fill_of_lt h]
    exact path_bound hb he hg h.le hp x

theorem path_step (hg : ∀ j, 1 ≤ g j) (b : ℝ) (F : ℕ → Op) (n k : ℕ) (e x : Plane) :
    F k (path b F g n e x k) = path b F g n e x (k+1) := by
  rw [path, path, transport_eq hg, transport_eq hg, segment_succ, Nat.zero_add]
  change F k (⟪e, x⟫ • ((divisor g 0 n)⁻¹ • _)) =
    ⟪e, x⟫ • ((divisor g 0 n)⁻¹ • F k _)
  rw [map_smul, map_smul]

theorem path_end (hg : ∀ j, 1 ≤ g j) (b : ℝ) (F : ℕ → Op) (n : ℕ) (e x : Plane) :
    path b F g n e x n = ⟪e, x⟫ • block F g n (z b (block F g n) e) := by
  rw [path, transport, ratio, div_self (divisor_pos hg 0 n).ne', one_smul]

theorem fill_step (hg : ∀ j, 1 ≤ g j) (hk : k+1 < n)
    (b : ℝ) (F : ℕ → Op) (e x : Plane) :
    F k (fill b F g n e x k) = fill b F g n e x (k+1) := by
  rw [fill_of_lt (show k < n by omega), fill_of_lt hk, path_step hg]

/-- No lower estimate on the row enters this error bound. The deviation
occurs only at the final inward step. -/
theorem fill_residual (hb : 0 < b) (he : ‖e‖ = 1) (hg : ∀ j, 1 ≤ g j) (hk : k < n)
    (hx : x ∈ line (shear b (block F g n) e) e) :
    ‖fill b F g n e x (k+1) - F k (fill b F g n e x k)‖ ≤ ‖x‖ := by
  rcases (Nat.succ_le_of_lt hk).eq_or_lt with rfl | h
  · rw [fill_end, fill_of_lt hk, path_step hg, path_end hg]
    conv_lhs =>
      arg 1
      lhs
      rw [(mem_line he _ _ _).mp hx]
    rw [← smul_sub, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (heading_residual hb he _)).trans
      (projection_bound he _)
  · rw [fill_step hg h, sub_self, norm_zero]
    exact norm_nonneg _

theorem fill_eq_path (hb : 0 < b) (he : ‖e‖ = 1) (hg : ∀ j, 1 ≤ g j)
    (hl : b ≤ ‖((block F g n)†) e‖) (hx : x ∈ line (shear b (block F g n) e) e) (k : ℕ) :
    fill b F g n e x k = path b F g n e x k := by
  by_cases hk : k = n
  · subst k
    have h := (mem_line he _ _ _).mp hx
    rw [heading_exact hb hl] at h
    rw [fill_end, path_end hg, z_exact hb hl]
    exact h
  · exact ite_eq_right hk

theorem fill_step_exact (hb : 0 < b) (he : ‖e‖ = 1) (hg : ∀ j, 1 ≤ g j)
    (hl : b ≤ ‖((block F g n)†) e‖) (hx : x ∈ line (shear b (block F g n) e) e) (k : ℕ) :
    F k (fill b F g n e x k) = fill b F g n e x (k+1) := by
  rw [fill_eq_path hb he hg hl hx, fill_eq_path hb he hg hl hx, path_step hg]

theorem fill_eq_extend (hb : 0 < b) (he : ‖e‖ = 1) (hg : ∀ j, 1 ≤ g j)
    (hd : ∀ j, (F j).det = 1) (hl : b ≤ ‖((block F g n)†) e‖)
    (hx : x ∈ line (shear b (block F g n) e) e) (hk : k ≤ n) :
    fill b F g n e x k = Directions.extend F n x k :=
  extend_unique (z := fill b F g n e x) hd
    (fun j _ => fill_step_exact hb he hg hl hx j) (fill_end _ _ _ _ _ _) hk

theorem band_line_exact (hb : 0 < b) (he : ‖e‖ = 1) (hg : ∀ j, 1 ≤ g j)
    (hl : b ≤ ‖((block F g n)†) e‖) :
    line (shear b (block F g n) e) e = line (segment F 0 n) e := by
  rw [line_exact hb he hl, block_eq, line_smul (inv_ne_zero (divisor_pos hg _ _).ne')]

theorem band_perp_exact (hb : 0 < b) (he : ‖e‖ = 1) (hg : ∀ j, 1 ≤ g j)
    (hl : b ≤ ‖((block F g n)†) e‖) :
    perp (shear b (block F g n) e) e = perp (segment F 0 n) e := by
  rw [perp_exact hb he hl, block_eq, perp_smul (inv_ne_zero (divisor_pos hg _ _).ne')]

section Continuous

variable {X : Type*} [TopologicalSpace X] {A : X → ℕ → Op} {w : X → ℕ → ℝ}
  {v u : X → Plane}

theorem continuous_block (hA : ∀ j, Continuous fun t => A t j)
    (hw : ∀ j, Continuous fun t => w t j) (hg : ∀ t j, 1 ≤ w t j) (n : ℕ) :
    Continuous fun t => block (A t) (w t) n :=
  Directions.continuous_segment (B := fun t => scaled (A t) (w t))
    (fun j => ((hw j).inv₀ (fun t => (zero_lt_one.trans_le (hg t j)).ne')).smul (hA j)) 0 n

theorem continuous_transport (hA : ∀ j, Continuous fun t => A t j)
    (hw : ∀ j, Continuous fun t => w t j) (hg : ∀ t j, 1 ≤ w t j) (n k : ℕ) :
    Continuous fun t => transport (A t) (w t) n k := by
  simp only [fun t => transport_eq (hg t)]
  have hd : Continuous fun t => divisor (w t) 0 n := by
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
      simp only [divisor_succ, Nat.zero_add]
      exact ih.mul (hw n)
  exact (hd.inv₀ fun t => (divisor_pos (hg t) 0 n).ne').smul (Directions.continuous_segment hA 0 k)

theorem continuous_fill (hb : 0 < b) (hA : ∀ j, Continuous fun t => A t j)
    (hw : ∀ j, Continuous fun t => w t j) (hg : ∀ t j, 1 ≤ w t j)
    (hv : Continuous v) (hu : Continuous u) (n k : ℕ) :
    Continuous fun t => fill b (A t) (w t) n (v t) (u t) k := by
  by_cases hk : k = n
  · subst k
    simp only [fill_end]
    exact hu
  simp only [fill, ite_eq_right hk, path]
  have hi : Continuous fun t => ⟪v t, u t⟫ := hv.inner hu
  exact hi.smul ((continuous_transport hA hw hg _ _).clm_apply
    (continuous_z hb (continuous_block hA hw hg _) hv))

end Continuous

end Kirchhoff.Cascade.Clipping
