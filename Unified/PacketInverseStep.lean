module

public import Unified.PacketInversePassive
public import Damping.SparseTests

@[expose] public section

/-!
# Joint control of the old central transfers

The reduced systems have identical frequency and shear. Their difference
is linear in the frequency ratio even for a fast, remote label.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.Directions Damping.Arcs Set
open Damping.Waits (nodeGen err freq_pos)
open Weights.Cluster (Band Param Packets)

namespace Passive

def packetCost (H T : ℝ) :=
  8 * factor (2*Damping.Arcs.ceiling H) T ^ 2 * T + 4 * (1+2*Damping.Arcs.ceiling H)*factor (2*Damping.Arcs.ceiling H) T

variable {H T t s d k : ℝ} {c b : ℝ → ℝ}

theorem packet_difference
    (h : Tilt (2*Damping.Arcs.ceiling H) T k c) (h' : Tilt (2*Damping.Arcs.ceiling H) T k b)
    (hc : Continuous c) (hb : Continuous b)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (hd : |t-s| ≤ d) (he : ∀ u ∈ Icc 0 T, |c u-b u| ≤ d) (ρ : ℝ) :
    ‖ofPairOp (Rop k c ρ t) - ofPairOp (Rop k b ρ s)‖ ≤
      2 * packetCost H T * |ρ| * d := by
  have hn := (abs_nonneg _).trans hd
  have hu := h.base.pos
  have hf := factor_nonneg hu.le T
  have hp := h.transfer_plane_compare h' hc hb
    (rfl : ρ*k = ρ*k) (rfl : ρ*k = ρ*k) hn he ht hs
  simp only [scaleDiff,discrepancy,sub_self,abs_zero,mul_zero,zero_mul,add_zero] at hp
  refine hp.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hd
      (by positivity : 0 ≤ 4 * (1 + 2 * Damping.Arcs.ceiling H) * factor (2 * Damping.Arcs.ceiling H) T * |ρ|)))
    zero_le_two).trans_eq ?_)
  unfold packetCost
  ring

variable {a R α β γ ω L J E z F C I : ℝ} {V S H₀ : ℕ → ℝ} {l j K : ℕ}
    {A U : Cascade.Directions.Op}

theorem PacketStep.of_bound (hw : Schedule a R V S H₀)
    (ht : Test a R β γ ω L l) (hL : 0 ≤ L)
    (hg : Gains a L F C J E K) (hz : 0 ≤ z) (hF : 0 ≤ F)
    (hI : 0 ≤ I) (hcost : max 1 (packetCost H T) * I ≤ L * F)
    (hd : |t-s| ≤ I*z)
    (he : ‖A-U‖ ≤ 2 * packetCost H T * |ω / Damping.Waits.freq R a j| * (I*z)) :
    PacketStep a R V K l j C (F*z) t s A U := by
  have hI₁ : I ≤ L * F := (one_mul I).symm.trans_le
    ((mul_le_mul_of_nonneg_right (le_max_left ..) hI).trans hcost)
  have hI₂ := (mul_le_mul_of_nonneg_right (le_max_right ..) hI).trans hcost
  have hb : ‖A-U‖ ≤ 2 * L * |ω / Damping.Waits.freq R a j| * (F*z) := by
    refine he.trans ?_
    calc
      _ = 2 * |ω / Damping.Waits.freq R a j| * z * (packetCost H T * I) := by ring
      _ ≤ 2 * |ω / Damping.Waits.freq R a j| * z * (L * F) :=
        mul_le_mul_of_nonneg_left hI₂ (by positivity)
      _ = _ := by ring
  have hy : 2*L*L ≤ C := (le_mul_of_one_le_right (by positivity : 0 ≤ 2*L*L)
    (one_le_pow₀ hw.growth.le)).trans hg.factor
  have hfreq := Damping.Waits.freq_pos hw.rpos hw.apos l
  refine ⟨hd.trans ((mul_le_mul_of_nonneg_right
    (hI₁.trans (mul_le_mul_of_nonneg_right hg.scale hF)) hz).trans_eq (mul_assoc ..)),
    fun hj => ?_,?_,?_⟩
  · refine hb.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hF hz))
    exact (mul_le_mul_of_nonneg_left (ht.ratio hw hL hj)
      (by positivity : 0 ≤ 2*L)).trans ((mul_assoc _ _ _).symm.trans_le hg.factor)
  · refine hb.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hF hz))
    exact (mul_le_mul_of_nonneg_left (ht.fast hw j) (by positivity : 0 ≤ 2*L)).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hy hfreq.le))
  · refine hb.trans ?_
    rw [← mul_assoc (C * Damping.Waits.freq R a l)]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hF hz)
    refine (mul_le_mul_of_nonneg_left (ht.slow hw j) (by positivity : 0 ≤ 2*L)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy hfreq.le)
      (hw.errpos _).le

end Passive

namespace Restore.Clock.PacketSystem
open MeasureTheory

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {H B C : ℝ} {L : ℕ → support M → ℝ}
    {X : Type*} [TopologicalSpace X] {f : X → c.Path}
    {stop : X → ℕ → Packets D r → ℝ}

theorem phase_base (g : c.PacketSystem D r ν) (z : c.Path) (κ : ℕ → Packets D r → ℝ)
    (i : ℕ) {t : ℝ} (ht : t ∈ Icc 0 g.T) :
    g.β ≤ g.phaseField z κ i t := by
  rw [phaseField,Weights.Cluster.Candidate.extended,Damping.Arcs.extend_eq _ ht]
  exact le_add_of_nonneg_right (Weights.Cluster.strain_nonneg ν 0 _)

theorem Trials.phase_tilt (h : g.Trials f stop L H B C)
    (x : X) {i : ℕ} (hi : i < c.N)
    {k : ℝ} (hk : |k| ≤ 1) (hk₂ : 2*k^2 ≤ g.β) :
    Tilt (2*Damping.Arcs.ceiling H) g.T k (g.phaseField (f x) (stop x) i) :=
  (h.phaseControl x hi).tilt hk fun _ ht => hk₂.trans (g.phase_base _ _ i ht)

end Restore.Clock.PacketSystem

end Kirchhoff.Unified.Stage
