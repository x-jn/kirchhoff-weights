module

public import Unified.PacketPastJump
public import Unified.PacketPastWeight
public import Unified.StagePassiveBox
public import Damping.SpectralTrialCompare

@[expose] public section

/-!
# Total variation due to jumps of the trial stiffness

This is the part that vanishes as the scale goes to infinity. In
the corrected energy the separate derivative contributions are
instead absorbed by the fast propagation exponent.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Cascade Weights.Cluster
open Weights.Old (Period)
open Finset

variable {σ : Type} {p N : ℕ} [NeZero p] {c : Clock σ p (N+1)}
    {D : support (N+1) → Param} {r : support (N+1) → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {X : Type*} [TopologicalSpace X] {f : X → c.Path}
    {k : X → ℕ → Packets D r → ℝ} {L : ℕ → support (N+1) → ℝ}
    {H B C M I a R α : ℝ} {K W s t : ℕ}
    {P : ℕ → Period} {U : ℕ → ℝ}

theorem Trials.stiffness_jumps (q : g.Trials f k L H B C) (x : X)
    (hf : Damping.Arcs.ceiling H ≤ M)
    (hw : Ready a R α U c.short c.long K) (hp : Allowed c.short c.long W c.out)
    (ht : t ≤ c.center N)
    (hold : ∀ u < c.center N, g.TracksPeriod (f x) (k x) u M
      (I*c.trialWeight a R α U K u) (P u))
    (hj : ∀ u, u+1 < c.center N → (P u).curve 1 = (P (u+1)).curve 0) :
    ∑ u ∈ Ico s t, (if u+1 < t then
      |g.phaseField (f x) (k x) (u+1) 0 -
        g.phaseField (f x) (k x) u (g.phaseTime (f x) (k x) u)| else 0) ≤
      2 * |(1+M)*I| * amplitude a α W * total a R U c.long := by
  let w := c.trialWeight a R α U K
  have hd (u : ℕ) (hu : u ∈ Ico s t) :
      Period.Close (P u) (g.phasePeriod (f x) (k x) u) ((1+M)*(I*w u)) :=
    let hn := (mem_Ico.mp hu).2.trans_le ht
    q.phaseClose x (hn.trans (c.strict (Nat.lt_succ_self N))) hf (hold u hn)
  refine le_trans (b := 2 * ∑ u ∈ Ico s t, (1+M)*(I*w u)) ?_ ?_
  · refine Damping.Transfer.Arc.neighbors (fun j h => (hd j h).nonneg) ?_
    intro u hu
    by_cases h : u+1 < t
    · have hv : u+1 ∈ Ico s t :=
        mem_Ico.mpr ⟨(mem_Ico.mp hu).1.trans (Nat.le_succ _),h⟩
      have h₀ := (hd (u+1) hv).2 0 ⟨le_rfl,zero_le_one⟩
      have h₁ := (hd u hu).2 1 ⟨zero_le_one,le_rfl⟩
      rw [abs_sub_comm] at h₀
      rw [hj u (h.trans_le ht)] at h₁
      simp only [phasePeriod,Period.ofPhysical,mul_zero,mul_one] at h₀ h₁
      rw [ite_eq_left h,ite_eq_left h,add_comm ((1+M)*(I*w u))]
      exact (abs_sub_le _ _ _).trans (add_le_add h₀ h₁)

    rw [ite_eq_right h,ite_eq_right h,add_zero]
    exact (hd u hu).nonneg
  simp only [← Finset.mul_sum,← mul_assoc]
  rw [mul_assoc 2 (1+M) I,mul_assoc _ (amplitude ..)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    (hw.old_weight hp ht) (sum_nonneg (fun _ _ => (hw.weight_pos ..).le)) (by positivity)

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
