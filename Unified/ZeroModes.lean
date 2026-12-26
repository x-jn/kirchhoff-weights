module

public import Unified.ZeroData
public import Damping.Sine
public import Damping.GluePaste

@[expose] public section

/-!
# Recovery of positive modes from the counting measure

The dummy slot contributes no strain. The local energy growth lemma
applied on an arbitrarily long finite subinterval yields a common
compact-time comparison in all positive modes.
-/

noncomputable section
namespace Kirchhoff.Threshold.Zero

open Weights Set Filter MeasureTheory
open Damping.String (Solves stiffness stiffness_ge freq_cast)
open scoped Topology

variable {f g : ℝ → ℝ} {a b : ℝ → ℕ → ℝ}

theorem count_moment (h : Solves (fun _ => 0) (Ici 0) (data f) (data g) a b)
    (t : ℝ) (ht : 0 ≤ t) :
    Summable (fun n => freq n * ((freq n * a t (n+1))^2 + b t (n+1)^2)) := by
  have hm := (summable_nat_add_iff 1).mpr
    (integrable_count_iff.mp (h.2.2.domain t ht).weighted)
  refine Summable.of_nonneg_of_le (fun n => by have := freq_pos n; positivity) (fun n => ?_) hm
  have hn := freq_pos n
  simp only [Damping.Local.density,freq_cast,smul_eq_mul,Real.norm_eq_abs,sq_abs]
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem count_strain (h : Solves (fun _ => 0) (Ici 0) (data f) (data g) a b)
    (t : ℝ) (ht : 0 ≤ t) :
    Summable (fun n => (freq n * a t (n+1))^2) ∧
    Damping.Local.strain Measure.count (fun n : ℕ => (n : ℝ)) (a t) =
      ∑' n, (freq n * a t (n+1)) ^ 2 := by
  have hs : Summable (fun n => (freq n * a t (n+1))^2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (count_moment h t ht)
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      (le_mul_of_one_le_left (by positivity) (by simp [freq]))
  let F (n : ℕ) := ‖(n : ℝ) • a t n‖ ^ 2
  have hF (n : ℕ) : F (n+1) = (freq n * a t (n+1)) ^ 2 := by
    simp only [F,smul_eq_mul,Real.norm_eq_abs,sq_abs,freq_cast]
  have hsum : Summable (fun n => F (n+1)) := hs.congr fun n => (hF n).symm
  exact ⟨hs,(Damping.String.Lift.count_sum (show F 0 = 0 by simp [F]) hsum).2.trans
    (tsum_congr hF)⟩

theorem count_modes (h : Solves (fun _ => 0) (Ici 0) (data f) (data g) a b) :
    GlobalModes (fun n => freq n * coeff f n) (coeff g)
      (fun t n => freq n * a t (n+1)) (fun t n => b t (n+1)) := by
  have hm := Measure.ae_count_iff.mp h.2.2.modes
  refine ⟨?_,?_,fun t ht => (count_strain h t ht).1,?_,?_⟩
  · intro n
    exact ⟨congrArg (freq n * ·) (hm (n+1)).initialU,(hm (n+1)).initialV⟩
  · intro T hT
    have h' : Solves (fun _ => 0) (Ico 0 (T+1)) (data f) (data g) a b :=
      ⟨h.1,h.2.1,h.2.2.restrictTo Ico_subset_Ici_self ⟨le_rfl,by linarith⟩⟩
    obtain ⟨hc,K,hK,hL⟩ := h'.stiffness_control T ⟨hT.le,lt_add_one _⟩
    have hc₀ := stiffness_ge a 0
    refine ⟨stiffness a 0 * Real.exp (K*T),
      mul_pos (zero_lt_one.trans_le hc₀) (Real.exp_pos _),?_⟩
    intro t ht n
    have he := h'.growth (fun _ => le_rfl) hK (lt_add_one T) hc hL ht (n+1)
    rw [freq_cast,data_succ,data_succ] at he
    rw [add_comm]
    refine he.trans ?_
    rw [mul_right_comm (stiffness a 0)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    linarith only [le_mul_of_one_le_left (sq_nonneg (coeff g n)) hc₀]
  · intro t ht n
    exact ((hm (n+1)).du t ht).const_mul (freq n)
  · intro t ht n
    apply ((hm (n+1)).dv t ht).congr_deriv
    simp only [smul_eq_mul,freq_cast,(count_strain h t ht).2]
    ring

end Kirchhoff.Threshold.Zero

