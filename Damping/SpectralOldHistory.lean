module

public import Damping.SpectralTrialCompare
public import Weights.ClusterTrialCompare
public import Weights.ClusterScaled

@[expose] public section

/-!
# Full packet discrepancies on a common time scale

The coefficient used in the comparison is the globally extended
coefficient of the actual flight. For every retained node only the
values up to that node, on each actual physical interval, are read.
The starting point for a label outside a given support is zero.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
open MeasureTheory Set Cascade Weights.Cluster
open scoped Classical

variable {σ : Type} {p M n N : ℕ} [NeZero p] {c : Clock σ p M}
    {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    (a : c.PacketSystem D r ν) (z : c.Path) (κ : ℕ → Packets D r → ℝ)
    {ρ : ℕ → ℝ} {B F H C : ℝ}

def seedAt (j : Label) : Pair :=
  if hj : j ∈ support M then a.point z κ 0 ⟨j,hj⟩ else 0

theorem seedAt_mem (j : support M) :
    a.seedAt z κ j.val = a.point z κ 0 j := dite_eq_left j.property

theorem seedAt_off (j : Label) (hj : j ∉ support M) :
    a.seedAt z κ j = 0 := dite_eq_right hj

theorem error_deviations (h : Physical F N (a.phaseTime z κ) (a.phaseField z κ))
    (hr : ∀ i < n, a.ρ i = ρ i) (j : support M) :
    a.error z κ n j = deviations (h.regular ρ) (D j) (r j) (a.seedAt z κ j.val) n := by
  rw [seedAt_mem,error,Candidate.errors_eq]
  apply deviations_congr
  intro i hi t ht
  have hu := scaled_mem (a.phaseTime_mem z κ i).1 (Ico_subset_Icc_self ht)
  have hv := Icc_subset_Icc_right (a.phaseTime_mem z κ i).2 hu
  simp only [packed,hr i hi,phaseTime,phaseField,Candidate.extended]
  unfold phaseTime at hv
  rw [Damping.Arcs.extend_eq _ hv]

variable {a} {X : Type*} [TopologicalSpace X] {f : X → c.Path}
    {k : X → ℕ → Packets D r → ℝ} {L : ℕ → support M → ℝ}

theorem Trials.physical (q : a.Trials f k L H B C) (x : X)
    (hN : N ≤ c.N) (hT : a.T ≤ F) (hF : Damping.Arcs.ceiling H ≤ F) :
    Physical F N (a.phaseTime (f x) (k x)) (a.phaseField (f x) (k x)) := by
  have hc := fun i hi => (q.phaseControl x (i := i) (hi : i < c.N)).enlarge hF
  have hd := fun i => a.phaseTime_mem (f x) (k x) i
  refine ⟨fun i => (hd i).1,fun i => (a.phaseField_continuous _ _ i).continuousOn,
    fun i _ => (hd i).2.trans hT,?_,?_⟩
  · intro i hi t ht
    exact (hc i (hi.trans_le hN)).abs (Icc_subset_Icc_right (hd i).2 ht)
  intro i hi s hs t ht
  exact (hc i (hi.trans_le hN)).increment (Icc_subset_Icc_right (hd i).2 hs)
    (Icc_subset_Icc_right (hd i).2 ht)

theorem Trials.seedAt_bound (q : a.Trials f k L H B C) (x : X) (j : Label) :
    ‖a.seedAt (f x) (k x) j‖ ≤ C := by
  by_cases hj : j ∈ support M
  · rw [seedAt,dite_eq_left hj,point,Candidate.state_zero]
    exact (q.scale x).seed _
  rw [a.seedAt_off _ _ _ hj,norm_zero]
  exact zero_le_one.trans (q.scale x).size

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

