module

public import Kirchhoff.Gevrey.JointNorm
public import Kirchhoff.Gevrey.ActiveInverseControl
public import Kirchhoff.Gevrey.ComparePassiveJoint
public import Kirchhoff.Gevrey.AlignedOrbit

@[expose] public section

/-!
# Closing the comparison of arbitrary fixed points

Apply the two estimates with the actual joint distance as the input
bound. Their common gain is one quarter, uniformly in the comparison
mark, the two waiting lists and both final truncations.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Joint

open Cascade Trial Filter

variable {B : Box} {K n : ℕ} {p : Pattern B K} {η C b ε : ℝ}

theorem eventually_distance (h : ActiveInverse.PhysicalEstimate p η n C)
    (hC : 0 < C) (hη : 0 < η) (hf : ∀ᶠ o in Orbit.large p, o.FarBounds)
    (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ z in large p, z.x.Standard b → z.y.Standard b →
      z.Bound (M * B.tol z.J (z.m/4)) := by
  obtain ⟨A,hA,ha⟩ := eventually_active_control h hC hη hb hb'
  have hp := eventually_passive p (PhysicalBand.regular_pattern p).subproducts hf hb hb'
    (show 0 < (1/4:ℝ) by norm_num)
  refine ⟨2 * (A + 1), by positivity, ?_⟩
  filter_upwards [ha,hp] with z hx hy s t
  have h₀ := z.distance_nonneg
  have htol : 0 < B.tol z.J (z.m/4) := Scale.tol_pos B.ha₀ _ _
  have h₁ := hx z.distance z.bound_distance s t
  have h₂ := hy s t z.distance z.bound_distance
  have h₃ : z.Bound ((A + 1) * B.tol z.J (z.m/4) + z.distance/4) := by
    apply z.bound_of_estimates (by positivity)
    · intro a i hi
      exact (h₁ a i hi).trans (by linarith only [htol])
    · intro a i hi
      exact (h₂ a i hi).trans (by linarith only [mul_pos hA htol,htol])
  exact z.bound_iff.mpr (by linarith only [z.bound_iff.mp h₃,h₀])

theorem eventually_matched (h : ActiveInverse.PhysicalEstimate p η n C)
    (hC : 0 < C) (hη : 0 < η) (hf : ∀ᶠ o in Orbit.large p, o.FarBounds)
    (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ z in large p, z.x.Standard b → z.y.Standard b →
      MovingSpectrum.Matched z.x z.y z.P z.Q (M * B.tol z.J (z.m/4)) := by
  obtain ⟨A,hA,ha⟩ := eventually_distance h hC hη hf hb hb'
  obtain ⟨E,hE,he⟩ := eventually_spectral_matched p (OrbitTaylor.eventually_control p)
  refine ⟨E*A,mul_pos hE hA,?_⟩
  filter_upwards [ha,he] with z hz he s t
  rw [mul_assoc]
  exact he _ (hz s t)


/-- Every observation on a permitted list comes from one of the
standard orbits at the common integer rounding scale. -/
def Represents (p : Pattern B K) (J R : ℕ) (b : ℝ) (runs : Set Causal.Run) : Prop :=
  ∀ x ∈ runs, Causal.Window K (B.base J) x.count →
    ∃ o : Orbit p, o.Standard b ∧ o.J = J ∧ o.R = R ∧ x = Aligned.observe o

theorem eventually_comparison (h : ActiveInverse.PhysicalEstimate p η n C)
    (hC : 0 < C) (hη : 0 < η) (hf : ∀ᶠ o in Orbit.large p, o.FarBounds)
    (hb : 0 < b) (hb' : b ≤ 1) (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ (R : ℕ) (runs : Set Causal.Run), Represents p J R b runs →
      Causal.Comparison p.route.model K (B.base J) runs ε := by
  obtain ⟨M,hM,hm⟩ := eventually_matched h hC hη hf hb hb'
  filter_upwards [eventually_iff.mp hm, Aligned.orbit_stepComparison p hM.le hε]
    with J hJ hstep R runs hr
  apply Causal.StepComparison.comparison
  apply hstep
  intro m t x hx y hy hp
  obtain ⟨o,ho,hxJ,hxR,hxo⟩ := hr x hx hp.left
  obtain ⟨o',ho',hyJ,hyR,hyo⟩ := hr y hy hp.right
  refine ⟨o,o',hxo,hyo,hxJ,hyJ,?_⟩
  intro w P Q
  have hw (j : ℕ) : B.base J j / 2 ≤ w j := by
    have h₁ := (Finset.mem_Icc.mp (o.hw j)).1
    have h₂ := (Finset.mem_Icc.mp (o'.hw j)).1
    rw [hxJ] at h₁
    rw [hyJ] at h₂
    unfold w Aligned.common
    split <;> omega
  let z : Joint p := ⟨o,o',J,m,Aligned.cutoff m,w,hxJ,hyJ,hxR.trans hyR.symm,
    hp.internal.1,hw,P,Q⟩
  exact hJ z rfl ho ho'

#print axioms eventually_distance
#print axioms eventually_comparison

end Kirchhoff.Gevrey.Joint
