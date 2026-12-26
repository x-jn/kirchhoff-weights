module

public import Weights.FactorsNative
public import Weights.FactorsReference

@[expose] public section

/-!
# Uniform constants on a compact patch of a moving return

All comparisons of coefficients are made on normalized time. The
Lipschitz estimate therefore compares both full periods even when the
two durations differ.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Native

open Cascade.MarkTemplates Modal.Mark Weights.CutReference
open Weights.Coupled
open Gevrey.Averaging (Admissible)
open Set Filter Function
open scoped ContDiff

variable {β E J : ℝ} {B : Fin 4 → Return} {V : Set Key} {y : Key → Pair} {T : Key → ℝ}
    {m : MovingMarks β E B V y T} {k : Key} {S : Set Data₂}

structure Patch (m : MovingMarks β E B V y T) (k : Key) (S : Set Data₂) : Prop where
  compact : IsCompact S
  positive : ∀ p ∈ S, 0 < p.1.1
  state : ∀ p ∈ S, ContDiffAt ℝ ∞ (m.state k) p
  period : ∀ p ∈ S, ContDiffAt ℝ ∞ (m.period k) p
  mark : ∀ p ∈ S, MarkAt (B k.1) p (m.state k p) (m.period k p)

theorem Patch.smooth (h : Patch m k S) {u : Data₂ × ℝ} (hu : u.1 ∈ S) :
    ContDiffAt ℝ 1 (fun w : Data₂ × ℝ => (markedPeriod m k w.1).curve w.2) u := by
  have ht := ((h.period _ hu).comp u contDiffAt_fst).mul contDiffAt_snd
  have hz := (h.state _ hu).comp u contDiffAt_fst
  have hb : ContDiffAt ℝ ∞ (fun w : Data₂ × ℝ => w.1.1.1) u := by fun_prop
  have hf : ContDiffAt ℝ ∞ (fun w : Data₂ × ℝ => w.1.2) u := by fun_prop
  have hd := Modal.contDiff_flow_joint.contDiffAt.comp u (((hb.prodMk hf).prodMk hz).prodMk ht)
  have hc := (Modal.contDiff_coeff (ι := Fin 2) 0 1).contDiffAt.comp u (hd.of_le (by simp))
  simp only [comp_def,Modal.coeff,zero_add] at hc
  exact (hb.of_le (by simp)).add hc

theorem Patch.movement (h : Patch m k S) :
    ∀ᶠ L : ℝ in atTop, ∀ p ∈ S, ∀ q ∈ S,
      Weights.Old.Period.Close (markedPeriod m k p) (markedPeriod m k q) (L * dist p q) := by
  have ht : LocallyLipschitzOn S (m.period k) := by
    intro p hp
    obtain ⟨C,t,ht,hC⟩ := ((h.period _ hp).of_le (by simp : 1 ≤ (∞ : ℕ∞ω))).exists_lipschitzOnWith
    exact ⟨C,t,mem_nhdsWithin_of_mem_nhds ht,hC⟩
  have hc : LocallyLipschitzOn (S ×ˢ Icc (0:ℝ) 1)
      (fun w : Data₂ × ℝ => (markedPeriod m k w.1).curve w.2) := by
    intro w hw
    obtain ⟨C,t,ht,hC⟩ := (h.smooth (u := w) hw.1).exists_lipschitzOnWith
    exact ⟨C,t,mem_nhdsWithin_of_mem_nhds ht,hC⟩
  obtain ⟨A,hA⟩ := ht.exists_lipschitzOnWith_of_compact h.compact
  obtain ⟨D,hD⟩ := hc.exists_lipschitzOnWith_of_compact (h.compact.prod isCompact_Icc)
  filter_upwards [eventually_ge_atTop (A:ℝ),eventually_ge_atTop (D:ℝ)] with L hl hl' p hp q hq
  constructor
  · have h' := hA.dist_le_mul _ hp _ hq
    rw [Real.dist_eq] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right hl dist_nonneg)
  · intro u hu
    have h' := hD.dist_le_mul (p,u) ⟨hp,hu⟩ (q,u) ⟨hq,hu⟩
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right hl' dist_nonneg)

theorem Patch.ranges (h : Patch m k S) :
    ∀ᶠ H : ℝ in atTop, ∀ p ∈ S, Admissible H p.1.1 ∧ p.1.2 ≤ H ∧ ∀ i, p.2 i ^ 2 ≤ H := by
  have hc : Continuous (fun p : Data₂ => ‖p.2‖ ^ 2 + |p.1.2|) := by fun_prop
  obtain ⟨D,hD⟩ := h.compact.exists_bound_of_continuousOn hc.continuousOn
  have hb := compact_admissible h.compact continuous_fst.fst.continuousOn h.positive
  filter_upwards [hb,eventually_ge_atTop D] with H hβ hd p hp
  have hu : ‖p.2‖ ^ 2 + |p.1.2| ≤ H := (le_abs_self _).trans ((hD p hp).trans hd)
  refine ⟨hβ _ hp, (le_abs_self _).trans ((le_add_of_nonneg_left (sq_nonneg _)).trans hu),?_⟩
  intro i
  rw [← sq_abs,← Real.norm_eq_abs]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm p.2 i) 2).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans hu)

theorem Patch.durations (h : Patch m k S) :
    ∀ᶠ J : ℝ in atTop, ∀ p ∈ S, Admissible J (m.period k p) :=
  compact_admissible h.compact (fun p hp => (h.period p hp).continuousAt.continuousWithinAt)
    (fun p hp => (h.mark p hp).positive)

end Kirchhoff.Unified.Forecast.Native
