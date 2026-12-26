module

public import Damping.SpectralOldHistory
public import Damping.SpectralOldSupport

@[expose] public section

/-!
# The weighted error on the whole old prefix

A newly added label has zero initial datum in the old history.
Consequently its old deviation vanishes exactly even when the
two histories are evaluated on the enlarged label set.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
open MeasureTheory Set Cascade Weights.Cluster
open Weights.Cluster.Extension (law lift)

variable {σ σ₀ : Type} {p p₀ M M₀ N n : ℕ} [NeZero p] [NeZero p₀]
  {c : Clock σ p M} {c₀ : Clock σ₀ p₀ M₀}
  {b R : ℝ} {D : Label → Param}
  {ν : ∀ i, Measure (Band (D i) (Damping.Waits.freq R b i.1))}
  [∀ i, IsProbabilityMeasure (ν i)]


variable {a : c.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1) (law ν (support M))}
  {a₀ : c₀.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1) (law ν (support M₀))}
  {ρ W : ℕ → ℝ} {B C : ℝ}
  {z : c.Path} {z₀ : c₀.Path}
  {κ : ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1)) (support M) → ℝ} {κ₀ : ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1)) (support M₀) → ℝ}

def oldMass
    (a₀ : c₀.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1) (law ν (support M₀)))
    (a : c.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1) (law ν (support M)))
    (z₀ : c₀.Path) (z : c.Path)
    (κ₀ : ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1)) (support M₀) → ℝ) (κ : ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1)) (support M) → ℝ) (n : ℕ) :=
  ∑ j : support M, Damping.Waits.freq R b j.val.1 *
    ‖lift (Ω := fun j => Band (D j) (Damping.Waits.freq R b j.1)) (support M₀) (support M) (a₀.error z₀ κ₀ n) j -
      a.error z κ n j‖

theorem oldMass_eq (h₀ : Physical B N (a₀.phaseTime z₀ κ₀) (a₀.phaseField z₀ κ₀))
    (h : Physical B N (a.phaseTime z κ) (a.phaseField z κ))
    (hr₀ : ∀ i < n, a₀.ρ i = ρ i) (hr : ∀ i < n, a.ρ i = ρ i) :
    oldMass a₀ a z₀ z κ₀ κ n =
      Weights.Cluster.mass (h.regular ρ) (h₀.regular ρ) (support M) D (fun j => Damping.Waits.freq R b j.1) (a.seedAt z κ) (a₀.seedAt z₀ κ₀)
        (fun _ => true) b R n := by
  rw [oldMass,Weights.Cluster.mass]
  conv_rhs => rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro j _
  rw [norm_sub_rev,a.error_deviations _ _ h hr]
  by_cases hj : j.val ∈ support M₀
  · rw [Extension.lift_in _ _ hj,a₀.error_deviations _ _ h₀ hr₀]
    rfl
  rw [Extension.lift_out _ _ hj,a₀.seedAt_off _ _ _ hj]
  have he : deviations (h₀.regular ρ) (D j.val) (Damping.Waits.freq R b j.val.1) 0 n = 0 := by
    apply ContinuousMap.ext
    intro q
    change deviation (h₀.regular ρ) q (D j.val) 0 n = 0
    rw [hist,map_zero]
  simp only [ite_true]
  change _ = Damping.Waits.freq R b j.val.1 * ‖deviations (h.regular ρ) (D j.val) (Damping.Waits.freq R b j.val.1) _ n -
    deviations (h₀.regular ρ) (D j.val) (Damping.Waits.freq R b j.val.1) 0 n‖
  rw [he]

theorem oldMass_bound {start : ℕ}
    (hc : Budget b C ρ W start N) (hC : 1 ≤ C) (hR : 14*C ≤ R)
    (hsmall : boxFactor b C (Fintype.card Letter) R ≤ 1)
    (hB : 1 ≤ B) (hBC : 4 * B^2 * (1+B) ≤ C)
    (h₀ : Physical B N (a₀.phaseTime z₀ κ₀) (a₀.phaseField z₀ κ₀))
    (h : Physical B N (a.phaseTime z κ) (a.phaseField z κ))
    (hr₀ : ∀ i < N, a₀.ρ i = ρ i) (hr : ∀ i < N, a.ρ i = ρ i)
    (hD : ∀ j ∈ support M, ‖D j‖ + 2 ≤ C * Damping.Waits.freq R b j.1)
    (hseed : ∀ j ∈ support M, ‖a₀.seedAt z₀ κ₀ j‖ ≤ C ∧
      ‖a.seedAt z κ j - a₀.seedAt z₀ κ₀ j‖ ≤ C * W 0)
    (hstep : ∀ i < N, oldMass a₀ a z₀ z κ₀ κ i ≤ W i →
      ∀ s ∈ Icc 0 (min (a₀.phaseTime z₀ κ₀ i) (a.phaseTime z κ i)),
        |a₀.phaseTime z₀ κ₀ i - a.phaseTime z κ i| +
        |a₀.phaseField z₀ κ₀ i s - a.phaseField z κ i s| ≤ B * W i) :
    ∀ n ≤ N, oldMass a₀ a z₀ z κ₀ κ n ≤ boxFactor b C (Fintype.card Letter) R * W n := by
  have he {n : ℕ} (hn : n ≤ N) := oldMass_eq h₀ h
    (fun i hi => hr₀ i (hi.trans_le hn)) (fun i hi => hr i (hi.trans_le hn))
  intro n hn
  rw [he hn]
  refine hbox_induction (retained := fun _ _ => true) (e := fun _ => 0)
    hc hC hR hsmall (fun _ _ => le_rfl) (fun _ _ _ => rfl)
    (by simp [Weights.Cluster.cost,zero_le_one.trans hC]) (h.regular ρ) (h₀.regular ρ)
    (h.controls hB hBC hc.size) (h₀.controls hB hBC hc.size)
    ?_ hD (fun _ _ j hj _ => hseed j hj) (by simp) ?_ n hn
  · intro j _
    have hj : 1 ≤ scale R b j.1 :=
      (by linarith only [hC,hR] : (1:ℝ) ≤ R).trans (scale_ge (by linarith) hc.growth _)
    exact ⟨zero_le_one.trans hj,by change scale R b j.1 ≤ _; nlinarith⟩
  intro i hi hm t ht
  have hw := (hc.pos i hi.le).le
  rw [← he hi.le] at hm
  have hb (s : ℝ) (hs : s ∈ Icc 0 (min (a.phaseTime z κ i) (a₀.phaseTime z₀ κ₀ i))) :
      |a.phaseTime z κ i - a₀.phaseTime z₀ κ₀ i| +
      |a.phaseField z κ i s - a₀.phaseField z₀ κ₀ i s| ≤ B * W i := by
    rw [abs_sub_comm,abs_sub_comm (a.phaseField z κ i s)]
    rw [min_comm] at hs
    exact hstep i hi hm s hs
  refine (h.local_sub h₀ hB hBC hi (hc.size i hi) hw hb t ht).trans ?_
  rw [add_zero]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hw hC)
    (mul_nonneg (zero_le_one.trans hC) (hc.size i hi))

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

