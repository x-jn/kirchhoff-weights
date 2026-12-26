module

public import Kirchhoff.Gevrey.Duhamel

@[expose] public section

/-!
# Two-arc comparison for modal transfer maps

Arc lengths and the finite sets of modes are independent. Only the
frequency of the tested pair is required to coincide.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Duhamel

open Set Cascade Modal
open Cascade.PassiveTransfer (transfer)
open Cascade.Gluing (transferEquiv slot Pair)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M T μ β E L b b' s t δ : ℝ} {η : ι → ℝ} {η' : κ → ℝ}
    {z : State ι} {z' : State κ} {c d : ℝ → ℝ}

/-- The uniform bound on the coefficient and its first derivative comes
from the short-arc bootstrap, on the entire common interval. -/
theorem control_of_valid {u : Far.Arc ι} (h : Far.Arc.Valid μ β E L T b u) (hμ : 0 < μ) :
    Control (Far.Arc.control μ β E L) T (u.coeffAt b) := by
  refine ⟨le_max_left .., h.duration.trans h.upper, Factors.profile_continuous .., ?_⟩
  intro s hs
  obtain ⟨P, ha, hP⟩ := h.small
  obtain ⟨hl, hu, hd, he⟩ := ShortArcs.coefficient_bounds hμ h.lower h.offset h.energy ha hP hs
  have hh := Far.Bounds.of_interval hμ hl hu hd he
  exact ⟨_, ShortArcs.hasDerivAt_coeff b u.ρ u.z s,
    hh.one, hh.pos, hh.upper, hh.inverse, hh.first,
      by rw [abs_zero]; exact hh.Mpos.le⟩

theorem operator_eq (b : ℝ) (η : ι → ℝ) (z : State ι) (i : ι) (t : ℝ) :
    (transferEquiv b η z i t).toContinuousLinearMap =
      transfer (Factors.profile b η z) (η i) 0 t := by
  change (Gluing.transfer b η z i).pushCLM t = _
  rw [Gluing.pushCLM_eq_passiveTransfer]
  have h := PassiveTransfer.transfer_eq_passiveTransfer (s := 0) (t := t)
    (Factors.profile_continuous b η z) (β := b) (η := η) (z := z)
    (fun u _ => by simp [Factors.profile]) (η i)
  simpa only [sub_zero] using h.symm

theorem inverse_eq (b : ℝ) (η : ι → ℝ) (z : State ι) (i : ι) (t : ℝ) :
    (transferEquiv b η z i t).symm.toContinuousLinearMap =
      transfer (Factors.profile b η z) (η i) t 0 := by
  let A := transferEquiv b η z i t
  let B := transfer (Factors.profile b η z) (η i) t 0
  have ht : B * A.toContinuousLinearMap = 1 := by
    unfold A B
    rw [operator_eq]
    exact PassiveTransfer.inverse (Factors.profile_continuous b η z) _ _ _
  apply ContinuousLinearMap.ext
  intro q
  have he : B (A (A.symm q)) = A.symm q := by
    change (B * A.toContinuousLinearMap) (A.symm q) = _
    rw [ht]
    rfl
  rw [A.apply_symm_apply] at he
  exact he.symm

theorem transfer_slot (b : ℝ) (η : ι → ℝ) (z : State ι) (i : ι) (t : ℝ) :
    transfer (Factors.profile b η z) (η i) 0 t (slot z i) = slot (flow b η z t) i := by
  rw [← operator_eq]
  exact Gluing.transfer_push b η z i t


theorem Control.mono {A : ℝ} (h : Control M T c) (hA : M ≤ A) : Control A T c := by
  refine ⟨h.one.trans hA, h.time, h.continuous, ?_⟩
  intro u hu
  obtain ⟨c', hd, h'⟩ := h.bounds u hu
  exact ⟨c',hd,h'.one.trans hA,h'.pos,h'.upper.trans hA,h'.inverse.trans hA,
    h'.first.trans hA,h'.second.trans hA⟩

theorem Control.operator_bound (hc : Control M T (Factors.profile b η z))
    (i : ι) (ht : t ∈ Icc 0 T) :
    ‖(transferEquiv b η z i t).toContinuousLinearMap‖ ≤ growth M T ∧
    ‖(transferEquiv b η z i t).symm.toContinuousLinearMap‖ ≤ growth M T := by
  rw [operator_eq, inverse_eq]
  exact ⟨hc.transfer_bound _ (left_mem_Icc.mpr hc.time) ht,
    hc.transfer_bound _ ht (left_mem_Icc.mpr hc.time)⟩

theorem Control.operator_diff (hc : Control M T (Factors.profile b η z))
    (hd : Control M T (Factors.profile b' η' z'))
    (hδ : ∀ u ∈ Icc 0 T, |Factors.profile b η z u - Factors.profile b' η' z' u| ≤ δ)
    {i : ι} {j : κ} (hr : 0 ≤ η i) (heq : η i = η' j)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖(transferEquiv b η z i s).toContinuousLinearMap -
       (transferEquiv b' η' z' j t).toContinuousLinearMap‖ ≤ lip M T * η i * (δ + |s - t|) ∧
    ‖(transferEquiv b η z i s).symm.toContinuousLinearMap -
       (transferEquiv b' η' z' j t).symm.toContinuousLinearMap‖ ≤ lip M T * η i * (δ + |s - t|) := by
  rw [operator_eq, operator_eq, inverse_eq, inverse_eq, ← heq]
  exact ⟨hc.transfer_diff hd hδ hr (left_mem_Icc.mpr hc.time) hs ht,
    hc.reverse_diff hd hδ hr (left_mem_Icc.mpr hc.time) hs ht⟩

theorem euclidean_diff (P Q : Directions.PairOp) :
    ‖Directions.ofPairOp P - Directions.ofPairOp Q‖ ≤ 2 * ‖P - Q‖ := by
  have eq : Directions.ofPairOp P - Directions.ofPairOp Q =
      Directions.ofPairOp (P - Q) := by
    apply ContinuousLinearMap.ext
    intro v
    change Directions.ofPairOp P v - Directions.ofPairOp Q v = _
    rw [Directions.ofPairOp_apply, Directions.ofPairOp_apply, Directions.ofPairOp_apply,
      ← map_sub]
    rfl
  rw [eq]
  exact Directions.ofPairOp_bound _

theorem Control.euclidean_operator_diff (hc : Control M T (Factors.profile b η z))
    (hd : Control M T (Factors.profile b' η' z'))
    (hδ : ∀ u ∈ Icc 0 T, |Factors.profile b η z u - Factors.profile b' η' z' u| ≤ δ)
    {i : ι} {j : κ} (hr : 0 ≤ η i) (heq : η i = η' j)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖Directions.ofPairOp (transferEquiv b η z i s).toContinuousLinearMap -
       Directions.ofPairOp (transferEquiv b' η' z' j t).toContinuousLinearMap‖ ≤
       2 * lip M T * η i * (δ + |s - t|) ∧
    ‖Directions.ofPairOp (transferEquiv b η z i s).symm.toContinuousLinearMap -
       Directions.ofPairOp (transferEquiv b' η' z' j t).symm.toContinuousLinearMap‖ ≤
       2 * lip M T * η i * (δ + |s - t|) := by
  obtain ⟨h₁,h₂⟩ := hc.operator_diff hd hδ hr heq hs ht
  rw [mul_assoc 2, mul_assoc 2]
  exact ⟨(euclidean_diff ..).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num)),
    (euclidean_diff ..).trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))⟩

end Kirchhoff.Gevrey.Duhamel
