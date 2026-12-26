module

public import Unified.StageLossNew
public import Unified.StageLossOverlap

@[expose] public section

/-!
# Uniform estimates on the two arcs of the appended edge

The passive data are checked only at the initial node. The actual
and model velocities are then estimated by damped oscillator bounds.
A difference on the overlap costs one extra relative frequency
times the model size, even if the two endpoints differ.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Loss.New

open Damping.Arcs Cascade Finset Damping.Waits Real
open Forecast (trace passiveV trace_solves trace_zero)

variable {M : ℕ} {U T α e : ℝ} {S : ℕ → ℝ} (b : New M)

def coeff := stiffness ((activeAt M ∪ b.b.old) ∪ b.J) b.b.β b.x

structure Sampling (U T α : ℝ) (S : ℕ → ℝ) : Prop where
  control : Control b.H b.D b.coeff
  bound : b.H ≤ U^2
  duration : b.D ≤ b.H
  period : b.H ≤ T
  factor_le : factor b.H b.H ≤ U
  active : ∀ i ∈ activeAt M, factor b.H b.H * amp (b.x i 0) (b.v i 0) ≤ U
  passive : ∀ i ∈ b.b.old ∪ b.J, amp (b.x i 0) (b.v i 0) ≤ cutoff α S i.1
  old : ∀ i ∈ b.b.old, ‖b.s.z i‖ ≤ cutoff α S i.1
  low : ∀ i ∈ b.b.old, |b.b.ρ i| * ‖b.s.z i‖ ≤ 1

structure Difference (e : ℝ) : Prop where
  stop : |b.D-b.p.duration| ≤ e
  active : ∀ t, t ∈ Set.Icc 0 b.D → t ∈ Set.Icc 0 b.p.duration →
    ∀ i ∈ activeAt M, abs (|b.v i t| - |modelV b.b b.p b.s i t|) ≤ e
  coeff : ∀ t, t ∈ Set.Icc 0 b.D → t ∈ Set.Icc 0 b.p.duration →
    |b.coeff t - b.p.coeff t| ≤ e
  old : ∀ i ∈ b.b.old, ‖(b.x i 0, b.v i 0)-b.s.z i‖ ≤ e

variable {a R q : ℝ}

theorem solves {i : Label} (hi : i ∈ (activeAt M ∪ b.b.old) ∪ b.J) :
    Damped b.D (b.b.ρ i) (b.b.d i) b.coeff (b.x i) (b.v i) :=
  fun t ht => b.arc t ht i hi

theorem speeds (h : b.Sampling U T α S) (hd : b.Rates a R q U) : b.Speeds U T α S := by
  have hf := factor_nonneg h.control.pos.le b.D
  have hU := Forecast.factor_le h.control.pos.le h.duration
  refine ⟨h.bound,⟨h.control.time,h.duration.trans h.period⟩,
    ⟨b.regular.control.time,b.regular.time.2.trans h.period⟩,?_,?_,?_⟩
  · intro t ht i hi
    have ha : i ∈ activeAt M ∪ b.b.old := Finset.subset_union_left hi
    exact (le_amp_snd _ _).trans ((h.control.damped (hd.main i ha).1
      (b.solves (Finset.subset_union_left ha)) ht).trans
        ((mul_le_mul_of_nonneg_right hU (amp_nonneg _ _)).trans (h.active i hi)))
  · intro t ht i hi
    have hmem : i ∈ (activeAt M ∪ b.b.old) ∪ b.J ∧ 0 ≤ b.b.d i := by
      rcases mem_union.mp hi with hi|hi
      · have ha : i ∈ activeAt M ∪ b.b.old := Finset.subset_union_right hi
        exact ⟨Finset.subset_union_left ha,(hd.main i ha).1⟩
      · exact ⟨Finset.subset_union_right hi,(hd.recent i hi).1⟩
    exact (le_amp_snd _ _).trans ((h.control.damped hmem.2 (b.solves hmem.1) ht).trans
      (mul_le_mul (hU.trans h.factor_le) (h.passive i hi)
        (amp_nonneg _ _) (hf.trans (hU.trans h.factor_le))))
  · intro t ht i hi
    have ha : i ∈ activeAt M ∪ b.b.old := Finset.subset_union_right hi
    have hs := trace_solves b.regular.cont b.b b.s i
    have h₀ := b.regular.control.damped (hd.main i ha).1 hs ht
    simp only [passiveV, trace_zero b.regular.cont] at h₀
    have hf' := factor_nonneg h.control.pos.le b.p.duration
    have hu := (Forecast.factor_le h.control.pos.le b.regular.time.2).trans h.factor_le
    exact (le_amp_snd _ _).trans (h₀.trans
      (mul_le_mul hu (h.old i hi) (amp_nonneg _ _) (hf'.trans hu)))

theorem near (h : b.Sampling U T α S) (hd : b.Rates a R q U) (hv : b.Difference e) :
    b.Near (variation U T * e) := by
  have hU := (factor_nonneg h.control.pos.le b.H).trans h.factor_le
  have hT := h.control.pos.le.trans h.period
  have he := le_mul_of_one_le_left ((abs_nonneg _).trans hv.stop) (variation_one hU hT)
  refine ⟨hv.stop.trans he,?_⟩
  intro t ht hs i hi
  rcases mem_union.mp hi with hi|hi
  · exact (hv.active t ht hs i hi).trans he
  have ha : i ∈ activeAt M ∪ b.b.old := Finset.subset_union_right hi
  rw [model_old b.covered b.apart b.s hi]
  refine (magnitudes _ _).trans ?_
  refine overlap h.control b.regular.control (b.solves (Finset.subset_union_left ha))
    (trace_solves b.regular.cont b.b b.s i) (hd.main i ha).1 ?_ ?_ hv.coeff ht hs
    ((ht.2.trans h.duration).trans h.period)
    ((Forecast.factor_le h.control.pos.le (ht.2.trans h.duration)).trans h.factor_le)
  · simp only [passiveV,trace_zero b.regular.cont]
    exact hv.old i hi
  · simp only [passiveV,trace_zero b.regular.cont]
    exact h.low i hi

end Kirchhoff.Unified.Stage.Loss.New
