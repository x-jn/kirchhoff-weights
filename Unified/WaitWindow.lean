module

public import Unified.WaitFamily
public import Unified.TrialClockBounds
public import Unified.SelectBoxes

@[expose] public section

/-!
# Frequency bounds for an arbitrary waiting family

Only the geometric bounds of the certified frequency window are used.
The new damping law is evaluated pointwise, including at the displaced
frequencies, and is controlled by the supplied majorant. The scale
threshold works for all periods and all arrays in the factor box.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled Kirchhoff.Unified Filter

variable {γ φ g : ℝ → ℝ} {s : Certified γ φ} {ϑ μ : ℝ} {V S H : ℝ → ℕ → ℝ}

theorem window_boxes_general (w : Stage.WaitFamily s.a s.A ϑ g V S H) (D : ℝ) :
    ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧
      ∀ (p : ℕ) [NeZero p] (b : Values p), b ∈ Kirchhoff.Cascade.Factors.box s.lo s.hi →
      ∀ v ω : Label → ℝ, (∀ i, |v i - R * Ω s.a 1 (18/5) b i| ≤ D) →
      (∀ i, |ω i - v i| ≤ 1) →
      ∀ β C : ℝ, 0 < β → β ≤ 1 → 1 ≤ C*β → s.A^2 ≤ C →
        Sparse.FrequencyBox s.a R β s.A s.L C ω g (V R) (S R) (H R) := by
  have ht := w.toFamily.total_tendsto.const_mul s.L
  rw [mul_zero] at ht
  have hL : 1 ≤ s.L := le_max_left ..
  have hLp := zero_lt_one.trans_le hL
  filter_upwards [s.windows D,w.schedules,w.majorant,eventually_ge_atTop s.A,
    ht.eventually_le_const zero_lt_one] with R hR hw hd ha hs
  refine ⟨hR.1,?_⟩
  intro p hp b hb v ω hv hω β C hβ hβ' hC hsize
  have h := hR.2 p b hb v ω hv hω
  have hpos (i : Label) : 0 < ω i := zero_lt_one.trans_le (h.1 i).1
  have hcap (i : Label) := (h.1 i).2.1
  have hlo (i : Label) := (h.1 i).2.2
  have hdrag (i : Label) (j : ℕ) := hd j (ω i) (hpos i).le
  constructor
  · intro M m
    exact ⟨hw,hβ,hβ',hC,s.cap,hL,hsize,ha,hs,fun i _ => hpos i,fun i _ => hcap i,
      fun i _ => hlo i,h.2.1 m,fun i _ => w.nonneg _ (hpos i).le,fun i _ => hdrag i⟩
  intro i
  exact ⟨hβ',s.cap.trans (le_max_left ..),inv_pos.mpr hLp,(inv_mul_le_iff₀ hLp).mpr (hlo i),
    (hcap i).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
      (Waits.freq_pos hw.rpos hw.apos _).le),
    (hlo i).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (hpos i).le),
    w.nonneg _ (hpos i).le,hdrag i _ (hcap i)⟩

variable {p K : ℕ} [NeZero p] {z : Param p}

theorem ClockBounds.boxes_general (c : ClockBounds s) (h : s.Selected μ K z)
    (w : Stage.WaitFamily s.a s.A ϑ g V S H) :
    ∀ᶠ R : ℝ in atTop, ∀ ω : Label → ℝ,
      (∀ i, |ω i - R * Ω s.a 1 (18/5) (factors z) i| ≤ 1) →
      Sparse.FrequencyBox s.a R (1/2000) s.A s.L c.H ω g (V R) (S R) (H R) := by
  filter_upwards [window_boxes_general (s := s) w 1] with R hR ω hω
  exact hR.2 p _ h.chosen.box_mem ω ω hω (by simp) _ _ (by norm_num) (by norm_num)
    c.limits.lower c.limits.upper

theorem Selected.all_boxes_general (h : s.Selected μ K z)
    (w : Stage.WaitFamily s.a s.A ϑ g V S H) (D : ℝ) :
    ∀ᶠ R : ℝ in atTop, Select.AllBoxes s.a R (1/2000) s.A s.L D (factors z) g
      (V R) (S R) (H R) := by
  filter_upwards [window_boxes_general (s := s) w D] with R hR ω hω n
  let C := max (1/2000 : ℝ)⁻¹ (s.A^2)
  have hc : 1 ≤ C * (1/2000) := le_trans
    (by norm_num : (1:ℝ) ≤ (1/2000:ℝ)⁻¹ * (1/2000))
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by norm_num))
  exact (hR.2 p _ h.chosen.box_mem ω ω hω (by simp) _ C (by norm_num) (by norm_num)
    hc (le_max_right ..)).boxes (n+1) n

end Damping.Clusters.Certified
