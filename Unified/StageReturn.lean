module

public import Unified.StageLossReturns
public import Unified.BootstrapPeriods

@[expose] public section

/-!
# A moving periodic comparison with separate error constants

The launch discrepancy and the parameter discrepancy are combined
before applying the comparison lemma. The common factor then depends
only on the return window, root separation and frequency bounds.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Loss.New

open Cascade Damping.Arcs Finset
open Bootstrap (alignPrice moving_aligned)

variable {M : ℕ} {B : Finset Label} {H T m ν r σ τ w F b z e C : ℝ}
    {W ρ d η : Label → ℝ} {y u : Label → ℝ → ℝ} {i k : Label} (x : New M)

structure ReturnGains (H T m ν F C : ℝ) : Prop where
  stop : activePair (ceiling H) T / ν * alignPrice H T m 1 1 F ≤ C
  pair : activePair (ceiling H) T * alignPrice H T m 1 1 F ≤ C
  coeff : activeCoeff (ceiling H) T * alignPrice H T m 1 1 F ≤ C

theorem smooth_return
    (h : Bounded (B ∪ activeAt M) x.b.β H T r W ρ d x.x x.v)
    (h' : Bounded (activeAt M) b H T 0 0 η 0 y u)
    (hBA : Disjoint B (activeAt M))
    (hA : B ∪ activeAt M = activeAt M ∪ x.b.old ∪ x.J)
    (hi : i ∈ activeAt M) (hx : x.x i 0 = 0) (hy : y i 0 = 0)
    (hm : 0 < m) (hv : m ≤ |x.v i 0 + u i 0|)
    (hr : r ≤ z) (hj : ∀ j ∈ (activeAt M).erase i, deviation x.x x.v y u j ≤ z)
    (hq : dist (parameter (B ∪ activeAt M) B x.b.β x.x x.v 0)
      (b,energy (activeAt M) b y u 0) ≤ z)
    (hρ : ∀ j ∈ B, |ρ j| ≤ H*r*W j) (hρ' : ∀ j ∈ activeAt M, |ρ j| ≤ H)
    (hF : 0 ≤ F) (ha : ∀ j ∈ activeAt M, |ρ j-η j| ≤ F*r)
    (hd : ∀ j ∈ activeAt M, d j ≤ F*r)
    (hk : k ∈ activeAt M)
    (hh : Hit T τ w σ ν (ρ k) (x.x k) (x.v k) x.D)
    (hh' : Hit T τ w σ ν (η k) (y k) (u k) x.p.duration)
    (hc : ∀ t ∈ Set.Icc 0 x.p.duration, stiffness (activeAt M) b y t = x.p.coeff t)
    (hu : ∀ t ∈ Set.Icc 0 x.p.duration, ∀ j ∈ activeAt M, |u j t| = |modelV x.b x.p x.s j t|)
    (hg : ReturnGains H T m ν F C) (he : C*z ≤ e)
    (ho : ∀ j ∈ x.b.old, ‖(x.x j 0,x.v j 0)-x.s.z j‖ ≤ e) :
    x.Difference e := by
  have hz := h.scale.trans hr
  have hcard : (activeAt M).card ≤ 3 := by rw [Cascade.active_card]; split <;> decide
  obtain ⟨hal,ha₀,ha₁⟩ := moving_aligned h h' hBA hcard hi hx hy hm hv hr
    zero_le_one zero_le_one (by simpa only [one_mul] using hj)
    (by simpa only [mul_one] using hq) hρ hρ' hF ha hd
  refine ⟨?_,?_,?_,ho⟩
  · refine (hal.stop ha₀ ha₁ hk hh hh').1.trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hg.stop hz).trans he
  · intro t ht ht' j hj
    rw [← hu t ht' j hj]
    refine (magnitudes _ _).trans ?_
    refine (le_amp_snd _ _).trans ((hal.pair ha₀ ha₁ hj
      (Set.Icc_subset_Icc_right hh.mem.2 ht)).trans ?_)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hg.pair hz).trans he
  · intro t ht ht'
    rw [← hc t ht',coeff,← hA]
    refine (hal.coeff ha₀ ha₁ (Set.Icc_subset_Icc_right hh.mem.2 ht)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hg.coeff hz).trans he

end Kirchhoff.Unified.Stage.Loss.New
