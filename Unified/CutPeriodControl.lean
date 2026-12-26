module

public import Damping.ArcsTransmission
public import Weights.OldCutRange

@[expose] public section

/-!
# Passive transfer variation without a frequency cutoff

Use the unit time profile and the physical speed of the oscillator.
The energy comparison on that fixed interval is independent of the
speed. The perturbation then involves the change of speed and the
product of speed with coefficient error.
-/

noncomputable section

namespace Kirchhoff.Unified.CutPeriod

open Damping.Arcs Damping.Transfer Weights Weights.Old Cascade Filter Set
open scoped ContDiff

variable {p q : Period} {H ε : ℝ}

theorem read_unit (hp : Continuous p.curve) (ρ : ℝ) :
    p.U ρ = Oop 0 p.curve (p.speed ρ) 1 := by
  rw [Oop,mul_zero,neg_zero,zero_mul,Real.exp_zero,one_smul,Rop]
  apply ContinuousLinearMap.ext
  intro z
  rw [reduced_physical hp]
  simp [shear_apply,Period.U,turn]

structure Guard (H : ℝ) (p : Period) : Prop where
  valid : Period.Valid H p
  control : Control H 1 p.curve

def cost (H : ℝ) := 2 * factor H 1 ^ 2 * (2*H + H^2)

theorem cost_nonneg (hH : 0 ≤ H) : 0 ≤ cost H := by unfold cost; positivity

theorem Guard.compare (hp : Guard H p) (hq : Guard H q) (hc : Period.Close p q ε)
    (ρ σ : ℝ) :
    ‖Directions.ofPairOp (p.U ρ) - Directions.ofPairOp (q.U σ)‖ ≤
      cost H * (|ρ| * ε + |ρ-σ|) := by
  have hH := hp.control.pos
  have hε := hc.nonneg
  have hd : |p.duration| ≤ H := by
    rw [abs_of_pos (hp.valid.1.pos hp.control.one)]
    exact hp.valid.1.2
  have hd' : |q.duration| ≤ H := by
    rw [abs_of_pos (hq.valid.1.pos hq.control.one)]
    exact hq.valid.1.2
  have hs : |p.speed ρ| ≤ H * |ρ| := by
    rw [Period.speed,abs_mul]
    exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  have hs' : |p.speed ρ-q.speed σ| ≤ ε * |ρ| + H * |ρ-σ| := by
    refine (abs_sub_le _ (q.speed ρ) _).trans ?_
    rw [Period.speed,Period.speed,Period.speed,← sub_mul,← mul_sub,abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hc.1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hd' (abs_nonneg _))
  have ht := hp.control.original_compare hq.control hp.valid.2.1 hq.valid.2.1
    (show 0 = p.speed ρ * 0 by ring) (show 0 = q.speed σ * 0 by ring)
    le_rfl le_rfl hε hc.2 (right_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [origDiff,sub_self,abs_zero,mul_zero,add_zero,mul_one] at ht
  rw [read_unit hp.valid.2.1,read_unit hq.valid.2.1,← map_sub]
  refine (Directions.ofPairOp_bound _).trans
    ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  have ha : |p.speed ρ| * ε + |p.speed ρ-q.speed σ| * H ≤
      (2*H + H^2) * (|ρ| * ε + |ρ-σ|) := by
    refine (add_le_add (mul_le_mul_of_nonneg_right hs hε)
      (mul_le_mul_of_nonneg_right hs' hH.le)).trans ?_
    linarith only [show 0 ≤ 2 * H * |ρ-σ| + H^2 * |ρ| * ε by positivity]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (_root_.sq_nonneg (factor H 1)))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold cost; ring)

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : Z → Period} {S : Set Z}

theorem uniform_guard (hS : IsCompact S)
    (h : ∀ u : Z × ℝ, u.1 ∈ S → ContDiffAt ℝ 1 (periodPair F) u)
    (hp : ∀ x ∈ S, 0 < (F x).duration ∧ ∀ u, 0 < (F x).curve u) :
    ∀ᶠ H : ℝ in atTop, UniformPeriod F S H ∧ ∀ x ∈ S, Guard H (F x) := by
  have hv : ContinuousOn (fderiv ℝ (periodPair F)) (S ×ˢ Icc 0 1) :=
    fun u hu => ((h u hu.1).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨L,hL⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn hv
  filter_upwards [uniform_period hS h hp,eventually_ge_atTop L,eventually_ge_atTop 1]
    with H hF hL' hH
  refine ⟨hF,?_⟩
  intro x hx
  have hu := hF.valid x hx
  refine ⟨hu,hH,zero_le_one,fun t ht => (hu.2.2 t ht).2,?_,?_⟩
  · intro t ht
    have hH' := zero_lt_one.trans_le hH
    exact le_trans (mul_inv_cancel₀ hH'.ne').symm.le
      (mul_le_mul_of_nonneg_left (hu.2.2 t ht).1 hH'.le)
  intro t ht
  let A := fderiv ℝ (periodPair F) (x,t)
  have ha : ‖A‖ ≤ H := (hL (x,t) ⟨hx,ht⟩).trans hL'
  have hd : HasDerivAt (F x).curve (A (0,1)).2 t :=
    ((h (x,t) hx).differentiableAt one_ne_zero).hasFDerivAt.snd.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
  refine ⟨(A (0,1)).2,hd.hasDerivWithinAt,?_⟩
  rw [← Real.norm_eq_abs]
  exact ((norm_snd_le _).trans (A.le_opNorm (0,1))).trans (by simpa [Prod.norm_def] using ha)

theorem uniform_transfer (hS : IsCompact S)
    (h : ∀ u : Z × ℝ, u.1 ∈ S → ContDiffAt ℝ 1 (periodPair F) u)
    (hp : ∀ x ∈ S, 0 < (F x).duration ∧ ∀ u, 0 < (F x).curve u) :
    ∀ᶠ C : ℝ in atTop, ∀ x ∈ S, ∀ y ∈ S, ∀ ρ σ : ℝ,
      ‖Directions.ofPairOp ((F x).U ρ) - Directions.ofPairOp ((F y).U σ)‖ ≤
        C * (|ρ| * ‖x-y‖ + |ρ-σ|) := by
  obtain ⟨H,hH,hL,hG⟩ := ((eventually_ge_atTop 1).and (uniform_guard hS h hp)).exists
  filter_upwards [eventually_ge_atTop (cost H * H)] with C hC x hx y hy ρ σ
  have hc := hL.smooth x hx y hy
  rw [dist_eq_norm] at hc
  refine ((hG x hx).compare (hG y hy) hc ρ σ).trans ?_
  have hh : |ρ| * (H * ‖x-y‖) + |ρ-σ| ≤ H * (|ρ| * ‖x-y‖ + |ρ-σ|) := by
    rw [mul_add,mul_left_comm H |ρ|]
    exact add_le_add le_rfl (le_mul_of_one_le_left (abs_nonneg _) hH)
  refine (mul_le_mul_of_nonneg_left hh (cost_nonneg (zero_le_one.trans hH))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hC (by positivity)

end Kirchhoff.Unified.CutPeriod
