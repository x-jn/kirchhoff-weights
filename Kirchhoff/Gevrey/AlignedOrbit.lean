module

public import Kirchhoff.Gevrey.AlignedUniform
public import Kirchhoff.Gevrey.ShortFixedBand
public import Kirchhoff.Gevrey.MovingSpectrumTransfer

@[expose] public section

/-!
# From coefficient and duration estimates to the causal comparison

The labels of a tested gap need only be retained in both actual tables.
No bound on their generation by the cutoff of the shortened comparison
table is required. The same two-table estimate for the coefficient and
duration therefore suffices for every surviving test, even close to the
end of the common prefix.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Aligned

open Cascade Cascade.Trial Filter
open Causal (budget Window)
open MovingSpectrum (bandFactor bandFactor_nonneg)

variable {B : Box} {K J m W L : ℕ} {p : Pattern B K} {w : ℕ → ℕ}
  {o o' : Orbit p} {P : Plan m W L o.N w o.w} {Q : Plan m W L o'.N w o'.w}
  {C ε η : ℝ}

def observe (o : Orbit p) : Causal.Run :=
  ⟨o.w,o.N,PhysicalBand.phase p.route o.w o.transfer⟩

/-- This estimate covers tested labels beyond the smaller list of common modes. -/
theorem matched_orbits (h : MovingSpectrum.Matched o o' P Q η) :
    Matched K P Q o.transfer o'.transfer (bandFactor B K * η) := by
  intro s t hs i hi hl hr
  have hf := Duhamel.orbit_transfer_diff (o := o) (o' := o')
    (i := Trial.mode i hl) (j := Trial.mode i hr)
    (P.matched hs) (Q.matched hs) h.scale rfl rfl (h.diff s t hs)
  have hu : B.a^i.1 / B.a^(gen s) ≤ B.a^K := by
    rw [div_le_iff₀ (pow_pos B.ha₀ _), ← pow_add, add_comm K]
    exact pow_le_pow_right₀ B.ha.le (((mem_bands_iff ..).mp hi).1.1)
  exact hf.1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (Duhamel.stepCost_nonneg B)) h.nonneg)

def cellCost (B : Box) (K : ℕ) := max 0 (Far.cellFactor B.β B.E B.a B.L B.U B.D B.d B.d K)

theorem orbit_close (p : Pattern B K) :
    ∀ᶠ J : ℕ in atTop, ∀ o : Orbit p, o.J = J →
      Close p.route K o.w o.transfer (cellCost B K * Scale.eps J) := by
  filter_upwards [Orbit.eventually_iff.mp (Orbit.eventually_cellComparison p)] with
    J hJ o ho e he i hi j hj
  have hh := hJ o ho e he i hi j hj
  rw [ho] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Scale.eps_pos _).le)

/-- The comparison need only be checked on the chosen class of actual
clipped solutions. Different observations may come from different runs
of the finite fixed point argument. -/
def Profiles (p : Pattern B K) (J : ℕ) (runs : Set Causal.Run) (C : ℝ) : Prop :=
  ∀ m t, ∀ x ∈ runs, ∀ y ∈ runs, Causal.Pair K p.route.model.H (B.base J) m t x y →
    ∃ o o' : Orbit p, x = observe o ∧ y = observe o' ∧ o.J = J ∧ o'.J = J ∧
      let w := common (B.base J) m o.w o'.w
      ∀ (P : Plan m (budget K) (cutoff m) o.N w o.w)
        (Q : Plan m (budget K) (cutoff m) o'.N w o'.w),
        MovingSpectrum.Matched o o' P Q (C * B.tol J (m/4))

theorem Profiles.transfers {runs : Set Causal.Run} (h : Profiles p J runs C)
    (hc : ∀ o : Orbit p, o.J = J → Close p.route K o.w o.transfer (cellCost B K * Scale.eps J)) :
    Transfers p.route K (B.base J) runs (cellCost B K * Scale.eps J)
      (fun m => bandFactor B K * C * B.tol J (m/4)) := by
  intro m t x hx y hy hp
  obtain ⟨o,o',rfl,rfl,hJ,hJ',hm⟩ := h m t x hx y hy hp
  intro w P Q
  refine ⟨o.transfer,o'.transfer,rfl,rfl,hc _ hJ,hc _ hJ',?_⟩
  have hu := matched_orbits (hm P Q)
  rw [← mul_assoc] at hu
  exact hu

theorem orbit_stepComparison (p : Pattern B K) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ runs : Set Causal.Run, Profiles p J runs C →
      Causal.StepComparison p.route.model K (B.base J) runs ε := by
  have he := eventually_stepComparison p.prepared.returns p.prepared.finite
    B.ha B.hshift B.hratio (show 0 ≤ cellCost B K from le_max_left ..)
    (mul_nonneg (bandFactor_nonneg B K) hC) hε
  filter_upwards [he,orbit_close p] with J hJ hc runs h
  exact hJ runs (h.transfers hc)

/-- A convenient entry point when comparison is known on a class of
physical orbits. The class can include the common scale, the clipping
floor and any properties of the clipped fixed point used to obtain the
coefficient bound. -/
theorem orbit_comparison (p : Pattern B K) (n : ℕ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ (runs : Set Causal.Run) (U : Orbit p → Prop),
      (∀ x ∈ runs, Window K (B.base J) x.count →
        ∃ o : Orbit p, U o ∧ o.J = J ∧ x = observe o) →
      (∀ o o' : Orbit p, U o → U o' → o.J = J → o'.J = J →
        ∀ m : ℕ, 0 < m → ∀ w : ℕ → ℕ, (∀ j, n ≤ w j) →
          ∀ (P : Plan m (budget K) (cutoff m) o.N w o.w)
            (Q : Plan m (budget K) (cutoff m) o'.N w o'.w),
            MovingSpectrum.Matched o o' P Q (C * B.tol J (m/4))) →
      Causal.Comparison p.route.model K (B.base J) runs ε := by
  filter_upwards [orbit_stepComparison p hC hε, common_eventually B.ha B.hshift B.hratio K n]
    with J hJ hw runs U hu hc
  apply Causal.StepComparison.comparison
  apply hJ
  intro m t x hx y hy hp
  obtain ⟨o,ho,hxJ,hxo⟩ := hu _ hx hp.left
  obtain ⟨o',ho',hyJ,hyo⟩ := hu _ hy hp.right
  refine ⟨o,o',hxo,hyo,hxJ,hyJ,?_⟩
  have hxw := hp.left
  have hyw := hp.right
  rw [hxo] at hxw
  rw [hyo] at hyw
  exact hc o o' ho ho' hxJ hyJ m hp.internal.1 _ (hw hxw hyw m)

end Kirchhoff.Gevrey.Aligned

#print axioms Kirchhoff.Gevrey.Aligned.plans
#print axioms Kirchhoff.Gevrey.Aligned.Plan.walk_central
#print axioms Kirchhoff.Gevrey.Aligned.Plan.final_next
#print axioms Kirchhoff.Gevrey.Aligned.Plan.sum_skips
#print axioms Kirchhoff.Gevrey.Aligned.Plan.source_embed
#print axioms Kirchhoff.Gevrey.Aligned.Transfers.stepComparison
#print axioms Kirchhoff.Gevrey.Aligned.select_trial
#print axioms Kirchhoff.Gevrey.Aligned.orbit_comparison
