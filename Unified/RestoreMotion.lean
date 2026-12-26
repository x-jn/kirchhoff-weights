module

public import Damping.ArcsMotion

@[expose] public section

/-!
# Continuous stopped outputs on one common comparison window

These continuity statements do not require a second transversality
condition at the source or a lower bound for the signed square root
there. We use the continuous initial state at the source.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore

open Damping.Arcs Set

variable {X ι : Type*} [TopologicalSpace X]

private theorem continuous_of_change {E : Type*} [NormedAddCommGroup E]
    (f : X → E) (g : X → X → ℝ)
    (hc : ∀ z, Continuous (g z)) (hz : ∀ z, g z z = 0)
    (hb : ∀ z y, ‖f z - f y‖ ≤ g z y) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) (fun y => (dist_comm (f y) (f z)).trans_le
    ((dist_eq_norm _ _).trans_le (hb z y)))
  simpa only [hz] using (hc z).tendsto z

/-- Independent initial value problems stopped on one fixed gate.
No regularity of the stopping time is assumed. -/
structure Motion (I : Finset ι) (o : ι) (β K T r τ w ε m : ℝ)
    (W L ρ d : ι → ℝ) (x v : X → ι → ℝ → ℝ) (D : X → ℝ) : Prop where
  member : o ∈ I
  scale : Scale I K r W ρ d L
  initial : ∀ i ∈ I, Continuous (fun z => (x z i 0, v z i 0))
  control : ∀ z, Bounded I β K T r W ρ d (x z) (v z)
  hit : ∀ z, Hit T τ w ε m (ρ o) (x z o) (v z o) (D z)

namespace Motion

variable {I : Finset ι} {o i : ι} {β K T r τ w ε m : ℝ}
    {W L ρ d : ι → ℝ} {x v : X → ι → ℝ → ℝ} {D : X → ℝ}
    (h : Motion I o β K T r τ w ε m W L ρ d x v D)

include h

theorem deviation_continuous (z : X) (hi : i ∈ I) :
    Continuous (fun y => deviation (x z) (v z) (x y) (v y) i) :=
  ((continuous_const (y := (x z i 0, v z i 0))).sub (h.initial i hi)).norm

theorem envelope_continuous (z : X) (hi : i ∈ I) :
    Continuous (fun y => envelope (x z) (v z) (x y) (v y) i) :=
  continuous_const.add (h.initial i hi).norm

theorem distance_continuous (z : X) :
    Continuous (fun y => distance I L (x z) (v z) (x y) (v y)) :=
  continuous_finsetSum _ fun _ hi =>
    (continuous_const.mul (h.envelope_continuous z hi)).mul (h.deviation_continuous z hi)

omit h in
theorem distance_self (I : Finset ι) (L : ι → ℝ) (x v : ι → ℝ → ℝ) :
    distance I L x v x v = 0 := by simp [distance,deviation,amp_eq]

private def gap (I : Finset ι) (L : ι → ℝ) (K T : ℝ) (x v : X → ι → ℝ → ℝ)
    (i : ι) (z y : X) :=
  pairLip K T * (deviation (x z) (v z) (x y) (v y) i +
    L i * envelope (x z) (v z) (x y) (v y) i * distance I L (x z) (v z) (x y) (v y))

private theorem gap_continuous (z : X) (hi : i ∈ I) :
    Continuous (gap I L K T x v i z) :=
  continuous_const.mul ((h.deviation_continuous z hi).add
    ((continuous_const.mul (h.envelope_continuous z hi)).mul (h.distance_continuous z)))

omit h [TopologicalSpace X] in
private theorem gap_self (I : Finset ι) (L : ι → ℝ) (K T : ℝ) (x v : X → ι → ℝ → ℝ)
    (i : ι) (z : X) : gap I L K T x v i z z = 0 := by
  simp [gap,distance_self,deviation,amp_eq]

theorem duration : Continuous D := by
  refine continuous_of_change D (fun z y => gap I L K T x v o z y / m)
    (fun z => (h.gap_continuous z h.member).div_const _) (by simp [gap_self]) ?_
  intro z y
  rw [Real.norm_eq_abs]
  exact (h.hit z).difference (h.hit y) ((h.control z).signals.solves _ h.member)
    ((le_amp_fst _ _).trans ((h.control z).pair_delta (h.control y)
      h.scale h.member (h.hit y).mem))

theorem output (hi : i ∈ I) :
    Continuous (fun z => (x z i (D z), v z i (D z))) := by
  let speed := fun z => (|ρ i| * (1+ceiling K) + 2 * |d i|) *
    (factor (ceiling K) T * amp (x z i 0) (v z i 0))
  refine continuous_of_change _ (fun z y =>
    speed z * |D z-D y| + gap I L K T x v i z y) (fun z =>
      (continuous_const.mul (continuous_const.sub h.duration).abs).add (h.gap_continuous z hi))
    (by simp [gap_self]) ?_
  intro z y
  have hz := h.control z
  exact (amp_dist _ _ (x z i (D y)) (v z i (D y)) _ _).trans
    (add_le_add (hz.control.damped_increment (hz.damp i hi) (hz.signals.solves i hi)
      (h.hit z).mem (h.hit y).mem)
      (hz.pair_delta (h.control y) h.scale hi (h.hit y).mem))

theorem cost : Continuous (fun z => loss I d (v z) 0 (D z)) := by
  refine continuous_of_change _ (fun z y => r *
    (rateLip K T * distance I L (x z) (v z) (x y) (v y) * D z +
      4 * ceiling K * |D z-D y|)) ?_ (by simp [distance_self]) ?_
  · intro z
    have hc := h.distance_continuous z
    have hd := h.duration
    fun_prop
  · intro z y
    rw [Real.norm_eq_abs]
    exact (h.control z).loss_delta (h.control y) h.scale (h.hit z).mem (h.hit y).mem

/-- This estimate uses the physical transfer. Its ratio may be
arbitrary as long as the physical damping is nonnegative. -/
theorem original (k ξ : ℝ) (hd : 0 ≤ ξ * k) :
    Continuous (fun z => Oop k (curve I β T (x z)) ξ (D z)) := by
  refine continuous_of_change _ (fun z y => origDiff (ceiling K) T ξ ξ (ξ*k) (ξ*k)
    (coeffLip K T * distance I L (x z) (v z) (x y) (v y)) |D z-D y|) ?_
    (by simp [origDiff,distance_self]) ?_
  · intro z
    have hc := h.distance_continuous z
    have hh := h.duration
    unfold origDiff
    fun_prop
  · intro z y
    have hz := h.control z
    have hy := h.control y
    refine hz.curve_control.original_compare hy.curve_control hz.continuous hy.continuous
      rfl rfl hd hd (mul_nonneg (coeffLip_nonneg hz.toWindow.pos.le T)
        (distance_nonneg h.scale.nonneg _ _ _ _)) ?_ (h.hit z).mem (h.hit y).mem
    intro u hu
    rw [curve, curve, extend_eq _ hu, extend_eq _ hu]
    exact hz.coeff_delta hy h.scale hu

theorem reduced (k ξ : ℝ) (hd : 0 ≤ ξ * k) :
    Continuous (fun z => Rop k (curve I β T (x z)) ξ (D z)) := by
  have he : Continuous (fun z => Real.exp (ξ*k*D z)) :=
    (continuous_const.mul h.duration).rexp
  refine (he.smul (h.original k ξ hd)).congr ?_
  intro z
  change Real.exp (ξ*k*D z) • Oop k (curve I β T (x z)) ξ (D z) = _
  simp only [Oop,smul_smul,← Real.exp_add,neg_mul,add_neg_cancel,
    Real.exp_zero,one_smul]

end Motion
end Kirchhoff.Unified.Stage.Restore
