module

public import Damping.SpectralOldHold
public import Damping.SpectralOldReading
public import Damping.SpectralOldBudget

@[expose] public section

/-!
# Estimates consumed by the selection, passive and energy updates

One constant pays for the centre shifts and for the duration and
coefficient on each retained period. The energy update keeps the
small damping factor. The packet estimate includes the last middle.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
open MeasureTheory Set Cascade Weights.Cluster
open Weights.Cluster.Extension (law lift base)
open Damping.Waits (cutoff)

variable {σ σ₀ : Type} {p p₀ M N n : ℕ} [NeZero p] [NeZero p₀]
  {c : Clock σ p (M+1)} {c₀ : Clock σ₀ p₀ M}
  {b R : ℝ} {D : Label → Param}
  {ν : ∀ i, Measure (Band (D i) (Damping.Waits.freq R b i.1))}
  [∀ i, IsProbabilityMeasure (ν i)]

variable {a : c.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1) (law ν (support (M+1)))}
  {a₀ : c₀.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1) (law ν (support M))}
  {V : ℕ → ℝ} {k i : ℕ} {α E J w : ℝ} {A : Finset (support (M+1))}
  {H B C B₀ C₀ δ η e m : ℝ}
  {X X₀ : Type*} [TopologicalSpace X] [TopologicalSpace X₀]
  {z : X → c.Path} {z₀ : X₀ → c₀.Path}
  {κ : X → ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1)) (support (M+1)) → ℝ}
  {κ₀ : X₀ → ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1)) (support M) → ℝ}
  {L : ℕ → support (M+1) → ℝ} {L₀ : ℕ → support M → ℝ}
  {τ τ₀ v : ℕ → ℝ} {x : X} {x₀ : X₀}

open Kirchhoff.Gevrey.Averaging (Admissible)

variable {K : ℕ} {P F I : ℝ}

structure OldHistory
    (a₀ : c₀.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1) (law ν (support M)))
    (a : c.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1) (law ν (support (M+1))))
    (α : ℝ) (V : ℕ → ℝ) (k : ℕ) (P F I : ℝ) (z₀ : c₀.Path) (z : c.Path)
    (κ₀ : ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1)) (support M) → ℝ)
    (κ : ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1)) (support (M+1)) → ℝ) : Prop where
  mass : ∀ i ≤ c.center M, oldMass a₀ a z₀ z κ₀ κ i ≤
    boxFactor b P (Fintype.card Letter) R * c.trialWeight b R α V k i
  close : ∀ i < c.center M, OldClose a₀ a (Stage.radius b R V c.short c.long c.out i)
    (I * c.trialWeight b R α V k i) z₀ z κ₀ κ i
  hold : ∀ i < c.center M, a.TracksPeriod z κ i F
    (I * c.trialWeight b R α V k i) (a₀.phasePeriod z₀ κ₀ i)

namespace OldHistory
variable {y : c.Path} {y₀ : c₀.Path}
  {l : ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1)) (support (M+1)) → ℝ}
  {l₀ : ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1)) (support M) → ℝ}
  (h : OldHistory a₀ a α V k P F I y₀ y l₀ l)

include h

theorem time (i : ℕ) (hi : i < c.center M) :
    |a₀.phaseTime y₀ l₀ i - a.phaseTime y l i| ≤ I * c.trialWeight b R α V k i :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans ((h.close _ hi).arc 0 ⟨le_rfl,a.time⟩)

theorem field (i : ℕ) (hi : i < c.center M) (t : ℝ) (ht : t ∈ Icc 0 a.T) :
    |a₀.phaseField y₀ l₀ i t - a.phaseField y l i t| ≤ I * c.trialWeight b R α V k i :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans ((h.close _ hi).arc t ht)

theorem centers (i : ℕ) (hi : i < c.center M) (j : support (M+1)) :
    ‖a₀.pointAt y₀ l₀ j.val i - a.point y l i j‖ ≤ I * c.trialWeight b R α V k i := by
  have hu := (h.close _ hi).points j
  by_cases hj : j.val ∈ support M
  · rw [Extension.base_in _ _ hj] at hu
    rw [pointAt,dite_eq_left hj]
    exact hu
  rw [Extension.base_out _ _ hj] at hu
  rw [pointAt,dite_eq_right hj]
  exact hu

theorem seed (j : Label) (hj : j ∈ support (M+1)) (hN : 0 < c.center M) :
    ‖a.seedAt y l j - a₀.seedAt y₀ l₀ j‖ ≤ I * c.trialWeight b R α V k 0 := by
  rw [norm_sub_rev,seedAt,seedAt,dite_eq_left hj]
  exact h.centers 0 hN ⟨_,hj⟩

theorem costs {G : ℝ} (hw : Schedule b R V c.short c.long) (hG : I ≤ G)
    (i : ℕ) (hi : i < c.center M) :
    |a.cost y l i - a₀.cost y₀ l₀ i| ≤
      G * (Stage.radius b R V c.short c.long c.out i * c.trialWeight b R α V k i) := by
  rw [abs_sub_comm]
  refine (h.close i hi).cost.trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right hG
    (mul_nonneg (hw.radius_pos c.out i).le (hw.weight_pos ..).le)

theorem overlap (i : ℕ) (hi : i < c.center M)
    (t : ℝ) (ht : t ∈ Icc 0 (min (a.phaseTime y l i) (a₀.phaseTime y₀ l₀ i))) :
    |a.phaseTime y l i - a₀.phaseTime y₀ l₀ i| +
      |a.phaseField y l i t - a₀.phaseField y₀ l₀ i t| ≤ I * c.trialWeight b R α V k i := by
  rw [abs_sub_comm,abs_sub_comm (a.phaseField ..)]
  exact (h.close i hi).arc t (Icc_subset_Icc_right
    ((min_le_left ..).trans (a.phaseTime_mem y l i).2) ht)

end OldHistory

set_option maxHeartbeats 350000 in
theorem history_of_steps
    (q₀ : a₀.Trials z₀ κ₀ L₀ H B₀ C) (q : a.Trials z κ L H B C)
    (s₀ : a₀.Stops z₀ τ₀ v (fun _ => m) κ₀) (s : a.Stops z τ v (fun _ => m) κ)
    (x₀ : X₀) (x : X) (hτ : ∀ i < c₀.N, τ₀ i = τ i)
    (h : RetainedClock c₀ c)
    (hα : α ≤ R) (hδ : 0 < δ)
    (hp : PastBudget b R α H a.T C (oldRate a.β H a.T δ η m E J) V c.short c.long k K)
    (ho : Allowed c.short c.long K c.out)
    (hρ : a.ρ = timeUnit b R c.short c.long c.out)
    (hF : Damping.Arcs.ceiling H ≤ F)
    (hD : ∀ i < c₀.N, Admissible F (a₀.phaseTime (z₀ x₀) (κ₀ x₀) i))
    (hstep : ∀ i < c₀.N, OldStep a₀ a (activeSet c i) (L i)
      H α E J (c.trialWeight b R α V k i) δ η (Stage.radius b R V c.short c.long c.out i)
      (z₀ x₀) (z x) (κ₀ x₀) i) :
    OldHistory a₀ a α V k (pastBound H a.T C (oldRate a.β H a.T δ η m E J))
      F (oldRate a.β H a.T δ η m E J) (z₀ x₀) (z x) (κ₀ x₀) (κ x) := by
  let I := oldRate a.β H a.T δ η m E J
  let G := pastSize H a.T I
  let P := pastBound H a.T C I
  have he : c₀.N = c.center M := h.center le_rfl
  have hc : Budget b P (timeUnit b R c.short c.long c.out) (c.trialWeight b R α V k)
      (c.center M) c₀.N := by
    rw [he]
    exact hp.clock c.out ho M
  have hP : 1 ≤ P := (le_max_left ..).trans (le_max_left ..)
  have hC : C ≤ P := (le_max_right ..).trans (le_max_left ..)
  have hG : 1 ≤ G := (le_max_left ..).trans (le_max_left ..)
  have hT : a.T ≤ G := (le_max_right ..).trans (le_max_left ..)
  have hK : Damping.Arcs.ceiling H ≤ G := (le_max_left ..).trans (le_max_right ..)
  have hr : I ≤ G := (le_max_right ..).trans (le_max_right ..)
  have hz := old_history (U := activeSet c) (d := Stage.radius b R V c.short c.long c.out)
    q₀ q (s₀.change_reference hτ) s x₀ x hp.ready hp.passive hα hδ hc hP hp.threshold
    hp.small hG (le_max_right ..) hT hK hC hC hr (fun i _ => congrFun hρ i) hstep
  refine ⟨fun i hi => hz.1 _ (hi.trans_eq he.symm),fun i hi => hz.2 _ (hi.trans_eq he.symm),?_⟩
  intro i hi
  have hs := hi.trans_eq he.symm
  exact (hz.2 _ hs).tracks q₀ hs hF (hD _ hs)

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

