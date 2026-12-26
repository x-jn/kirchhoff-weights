module

public import Unified.StageCalendar
public import Weights.StageWeightInverse

@[expose] public section

/-!
# Both admissible weights on the actual collection of edges
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Damping.Waits Real
open Cascade.UniformInverse (Layout)
open Weights
open Weights.StageWeight (Fits)

variable {ι : Type*} {N M K : ℕ} {a R α : ℝ} {U S H : ℕ → ℝ}
    {p : ℕ → ℕ} {m : Layout ι (Fin N)} {w : ℕ → ℝ}

def layout (kind : Fin N → ι) (S H : ℕ → ℝ) (p : ℕ → ℕ) :
    Layout ι (Fin N) :=
  ⟨kind, fun e => p e.val, fun e => incoming S H (e.val+1)⟩

theorem layout_fits (kind : Fin N → ι) (S H : ℕ → ℝ) (p : ℕ → ℕ) :
    Fits (layout kind S H p) (edgeSteps S H p) :=
  fun _ => rfl

theorem Ratios.itinerary (hw : Ratios a α (nodeGen S H p) w) (ha : 1 < a)
    (hα : 0 < α) (hm : Fits m (edgeSteps S H p)) :
    Inverse.ItineraryWeight m (fun e i => w (Inverse.node m e i))
      (exp α) (a * exp α) := by
  have hex := one_le_exp_iff.mpr hα.le
  apply Inverse.of_chronological m w (fun i => (hw i).1)
  · intro e i hl hi
    let s := Inverse.node m e i
    have h0 : middle S H p e.val ≤ s := by
      unfold s
      rw [Inverse.node, hm.start_eq]
      exact Nat.le_add_right _ _
    have hb : s+1 < middle S H p (e.val+1) := hm.before_final e hl hi
    refine ⟨(hw s).2.1, (hw s).2.2.trans ?_⟩
    rw [nodeGen_of_edge S H p h0 (by omega : s < middle S H p (e.val+1)),
      nodeGen_of_edge S H p (h0.trans (Nat.le_succ s)) hb, Nat.sub_self, pow_zero]
    exact mul_le_mul_of_nonneg_right hex (hw _).1.le
  · intro e
    let s := Inverse.node m e (m.right e)
    have hm1 := generation_succ_le (generationSteps_pos S H p) s
    have hk : nodeGen S H p (s+1) - nodeGen S H p s ≤ 1 := by
      unfold nodeGen
      omega
    have hk' : a ^ (nodeGen S H p (s+1)-nodeGen S H p s) ≤ a := by
      simpa only [pow_one] using pow_le_pow_right₀ ha.le hk
    exact ⟨(hw s).2.1.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (exp_pos _).le ha.le) (hw _).1.le),
      (hw s).2.2.trans (mul_le_mul_of_nonneg_right
        (hk'.trans (le_mul_of_one_le_right (zero_le_one.trans ha.le) hex)) (hw _).1.le)⟩

theorem Schedule.pure_itinerary (h : Schedule a R U S H) (hα : 0 < α)
    (hm : Fits m (edgeSteps S H p)) :
    Inverse.ItineraryWeight m (fun e i => radius a R U S H p (Inverse.node m e i))
      (exp α) (a * exp α) :=
  (h.radius_ratios hα p).itinerary h.growth hα hm

theorem Schedule.extension_itinerary (h : Schedule a R U S H) (hα : 0 < α)
    {m : Layout ι (Fin (M+1))} (hm : Fits m (edgeSteps S H p)) (K : ℕ) :
    Inverse.ItineraryWeight m
      (fun e i => weight a R α U S H p K M (Inverse.node m e i))
      (exp α) (a * exp α) :=
  (h.ratios hα p K M).itinerary h.growth hα hm

end Kirchhoff.Unified.Stage
