module

public import Kirchhoff.Gevrey.ScaleTol
public import Kirchhoff.Gevrey.CausalSamples
public import Kirchhoff.Gevrey.FixedArcsClock

@[expose] public section

/-!
# Uniform bounds for all windows of the logarithmic clock

The phase comparison first fixes K and a positive test margin. The estimates
below then choose a threshold for J independent of the trial family and its
terminal index. In particular, there is no dependence of the timing bounds
on a choice of fixed points.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Filter
open Causal (Window budget)
open Cascade.Trial.ArcTable (fixedRadius FixedWindow)

variable {a : ℝ} {L : Shift} {r C D δ : ℝ} {J j k m N K : ℕ} {w : ℕ → ℕ}

theorem rad_eq (a : ℝ) (L : Shift) (r : ℝ) (J : ℕ) :
    rad a L r J = fixedRadius r (H a L J) := rfl

theorem window_cast (hw : Window K (base a L J) w) (m : ℕ) :
    (w m : ℝ) ∈ Set.Icc (H a L J (m/4)) (H a L J (m/4) + budget K) := by
  rw [Set.mem_Icc, ← cast_base, ← Nat.cast_add]
  exact_mod_cast Finset.mem_Icc.mp (hw m)

theorem window_fixed (hw : Window K (base a L J) w) (N : ℕ) :
    FixedWindow (H a L J) (budget K) N w :=
  fun m _ => window_cast hw m

theorem window_lower (hw : Window K (base a L J) w) (m : ℕ) :
    H a L J (m/4) ≤ (w m : ℝ) := (window_cast hw m).1

theorem window_nat_upper (hw : Window K (base a L J) w) (m : ℕ) :
    w m ≤ wait a L J (m/4) + budget K := (Finset.mem_Icc.mp (hw m)).2

theorem window_close (hw : Window K (base a L J) w) {w' : ℕ → ℕ}
    (hw' : Window K (base a L J) w') (m : ℕ) : w m - w' m ≤ budget K := by
  have h := (Finset.mem_Icc.mp (hw m)).2
  have h' := (Finset.mem_Icc.mp (hw' m)).1
  omega

theorem window_ge (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hw : Window K (base a L J) w) (m : ℕ) : J^2 ≤ w m := by
  exact_mod_cast (H_sq_le ha hL hg J (m/4)).trans (window_lower hw m)

theorem window_upper (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hK : budget K ≤ J^2) (hw : Window K (base a L J) w) (m : ℕ) :
    (w m : ℝ) ≤ 2 * H a L J (m/4) := by
  have hb : (budget K : ℝ) ≤ (J : ℝ)^2 := by exact_mod_cast hK
  linarith only [(window_cast hw m).2, hb, H_sq_le ha hL hg J (m/4)]

/-- Bound for all four edges, including the last edge whose second wait
lies in the next generation. -/
theorem window_length (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (hK : budget K ≤ J^2) (hw : Window K (base a L J) w) (m : ℕ) :
    (Cascade.Trial.length w m : ℝ) ≤ (3 + 4*a) * H a L J (m/4) := by
  have hn := (H_mono ha hL hg J (show (m+1)/4 ≤ m/4 + 1 by omega)).trans
    (H_next ha hL hg hJ (m/4))
  rw [Cascade.Trial.length, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  linarith only [window_upper ha hL hg hK hw m, window_upper ha hL hg hK hw (m+1),
    hn, H_one_le ha hL hg hJ (m/4)]

/-- A single lower threshold covers all windows and all marks. -/
structure Waits (a : ℝ) (L : Shift) (K J : ℕ) (w : ℕ → ℕ) : Prop where
  window : Window K (base a L J) w
  lower : ∀ m, H a L J (m/4) ≤ (w m : ℝ)
  upper : ∀ m, (w m : ℝ) ≤ 2 * H a L J (m/4)
  steps : ∀ m, (Cascade.Trial.length w m : ℝ) ≤ (3+4*a) * H a L J (m/4)
  large : ∀ m, J^2 ≤ w m

theorem eventually_budget (K : ℕ) : ∀ᶠ J : ℕ in atTop, budget K ≤ J^2 := by
  filter_upwards [eventually_ge_atTop (budget K)] with J hJ
  exact hJ.trans (Nat.le_self_pow (by decide) _)

theorem eventually_waits (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1) (K : ℕ) :
    ∀ᶠ J : ℕ in atTop, ∀ w : ℕ → ℕ, Window K (base a L J) w → Waits a L K J w := by
  filter_upwards [eventually_ge_atTop 1, eventually_budget K] with J hJ hK w hw
  exact ⟨hw, window_lower hw, window_upper ha hL hg hK hw,
    window_length ha hL hg hJ hK hw, window_ge ha hL hg hw⟩

theorem Waits.count_tol (hw : Waits a L K J w) (ha : 1 < a) (hL : 0 < L.x)
    (hg : 1 < a * FarSum.profile L 1) (hJ : 1 ≤ J) (h : j/4 ≤ k) :
    (w j : ℝ) * tol a J k ≤ 4 * ((J:ℝ)^2 * eps J) := by
  have hp := (tol_pos (zero_lt_one.trans ha) J k).le
  apply (mul_le_mul_of_nonneg_right (hw.upper j) hp).trans
  linarith only [H_tol_bound ha hL hg hJ h]

/-- A pointwise error on a matched return is counted for the entire
shorter half. On the unmatched suffix one pays only the fixed budget. -/
theorem eventually_angle_error (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (K : ℕ) (hC : 0 ≤ C) (D : ℝ) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ {w : ℕ → ℕ}, Window K (base a L J) w →
      ∀ {j k : ℕ}, j/4 ≤ k → ∀ {x y : ℝ}, x ≤ C * tol a J k → y ≤ D * eps J →
      2 * w j * x + 2 * budget K * y ≤ δ := by
  filter_upwards [eventually_ge_atTop 1, eventually_waits ha hL hg K,
    eventually_pow_eps 2 (8*C) (half_pos hδ),
    eventually_eps (2 * budget K * D) (half_pos hδ)] with J hJ hw h₁ h₂ w h j k hj x y hx hy
  have ht := mul_le_mul_of_nonneg_left ((hw w h).count_tol ha hL hg hJ hj) hC
  have h₃ := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) (w j))
  have h₄ := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) (budget K))
  linarith only [ht, h₁, h₂, h₃, h₄]

open Cascade Cascade.BandLimit

/-- Here the order, cutoff, count arrays and witnesses of failure are all
quantified after J. This is the comparison premise used by chronological
integer selection. -/
theorem eventually_step_comparison (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (K : ℕ) (hC : 0 ≤ C) (D : ℝ) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ (M : Model) (runs : Set Causal.Run),
      (∀ m t, ∀ x ∈ runs, ∀ y ∈ runs, Causal.Pair K M.H (base a L J) m t x y →
        ∀ j, Inside t.2.1 t.2.2 j → j ≤ m →
          ∃ u v : ℝ, 0 ≤ v ∧ u ≤ C * tol a J (m/4) ∧ v ≤ D * eps J ∧
          Causal.Both x y t.1 j (Elliptic.angle (M.U t.1 j)) u v) →
      Causal.StepComparison M K (base a L J) runs δ := by
  filter_upwards [eventually_angle_error ha hL hg K hC D hδ] with J hJ M runs h
  intro m t x hx y hy hp j hj hjm
  obtain ⟨u, v, hv, hu, hv', hc⟩ := h m t x hx y hy hp j hj hjm
  exact ⟨u, v, hv, hJ hp.left (Nat.div_le_div_right hjm) hu hv', hc⟩

#print axioms eventually_waits
#print axioms eventually_step_comparison

end Kirchhoff.Gevrey.Scale
