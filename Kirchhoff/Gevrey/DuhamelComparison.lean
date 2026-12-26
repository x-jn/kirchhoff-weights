module

public import Kirchhoff.Gevrey.DuhamelMoments

@[expose] public section

/-!
# The passive terms in the active comparison

Both the restored initial state and the subsequent trajectory see a small
gain. For two arbitrary matched nodes the gain is measured against the
weighted supremum of their passive differences. For two consecutive
nodes of a single trial it is measured against the generation tolerance.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Duhamel

open Set Cascade
open Cascade.Trial
open Cascade.Gluing (Pair)
open Scale (rad tol rad_pos)

variable {N N' B J : ℕ} {w w' : ℕ → ℕ} {β E M T ε D a : ℝ} {L : Shift} {r q U V : ℝ}
    {x : Table N w Pair} {y : Table N' w' Pair}
    {d : Data N w Pair} {d' : Data N' w' Pair}
    {ω : Mode N → ℝ} {ω' : Mode N' → ℝ} {σ σ' : ℕ → ℝ}
    {s t : Node N w} {s' : Node N' w'}

structure Comparison (β E T ε D : ℝ)
    (ω : Mode N → ℝ) (ω' : Mode N' → ℝ) (σ σ' : ℕ → ℝ)
    (x : Table N w Pair) (y : Table N' w' Pair) (s : Node N w) (s' : Node N' w') : Prop where
  position : |(∑ i ∈ (activeModes s)ᶜ, (x s i).1 ^ 2) -
      (∑ i ∈ (activeModes s')ᶜ, (y s' i).1 ^ 2)| ≤ ε * D
  velocity : |(∑ i ∈ (activeModes s)ᶜ, (x s i).2 ^ 2) -
      (∑ i ∈ (activeModes s')ᶜ, (y s' i).2 ^ 2)| ≤ ε * D
  feedback : ArcStability.Feedback T ε D (profile β E ω σ x s) (profile β E ω' σ' y s')
      (positions β E ω σ x s) (positions β E ω' σ' y s')

theorem Moments.compare (hm : Moments a L r q U V M T ε J)
    (hB : N ≤ B) (hB' : N' ≤ B) (he : edge s = edge s')
    (hc : Control M T (profile β E ω σ x s)) (hc' : Control M T (profile β E ω' σ' y s'))
    (ρ : Label → ℝ)
    (hr : ∀ i, rates ω σ s i = ρ i.val) (hr' : ∀ i, rates ω' σ' s' i = ρ i.val)
    (hp : ∀ i ∈ passiveSet B (edge s), 0 ≤ ρ i.val)
    (hu : ∀ i ∈ passiveSet B (edge s), ρ i.val ≤ U * a^i.val.1)
    (hx : x ∈ d.box) (hy : y ∈ d'.box)
    (hR : d.R = rad a L r J) (hR' : d'.R = rad a L r J)
    (hd : (cost M T + 2) * (∑ i ∈ passiveSet B (edge s),
      rad a L r J i.val.1 * ‖padded B (x s) i - padded B (y s') i‖) ≤ ε * D) :
    Comparison β E T ε D ω ω' σ σ' x y s s' := by
  let R : Mode B → ℝ := fun i => rad a L r J i.val.1
  have hx' (i : Mode B) (hi : i ∈ passiveSet B (edge s)) : ‖padded B (x s) i‖ ≤ R i := by
    have h := padded_bound hx (by rw [hR]; exact fun l => (rad_pos ..).le) hi
    rw [hR] at h
    exact h
  have hy' (i : Mode B) (hi : i ∈ passiveSet B (edge s)) : ‖padded B (y s') i‖ ≤ R i := by
    rw [he] at hi
    have h := padded_bound hy (by rw [hR']; exact fun l => (rad_pos ..).le) hi
    rw [hR'] at h
    exact h
  have h₀ : 0 ≤ ∑ i ∈ passiveSet B (edge s), R i * ‖padded B (x s) i - padded B (y s') i‖ :=
    Finset.sum_nonneg fun i _ => mul_nonneg (rad_pos ..).le (norm_nonneg _)
  have h₁ := (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (cost_nonneg M T) : (2:ℝ) ≤ cost M T + 2) h₀).trans hd
  have h₂ := (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2) : cost M T ≤ cost M T + 2) h₀).trans hd
  exact ⟨(trial_initial hB hB' he R hx' hy' (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (fun z => (coords z).1)).trans h₁,
    (trial_initial hB hB' he R hx' hy' (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (fun z => (coords z).2)).trans h₁,
    trial_feedback hB hB' he hc hc' ρ hr hr' R hx' hy' hp h₂
      (hm.coefficient _ (fun i => ρ i.val) hp hu)⟩

/-- Comparison of two arbitrary nodes at one edge, possibly in distinct
truncations and with distinct waiting schedules. -/
theorem Moments.paired (hm : Moments a L r q U V M T ε J)
    (hB : N ≤ B) (hB' : N' ≤ B) (he : edge s = edge s')
    (hc : Control M T (profile β E ω σ x s)) (hc' : Control M T (profile β E ω' σ' y s'))
    (ρ : Label → ℝ)
    (hr : ∀ i, rates ω σ s i = ρ i.val) (hr' : ∀ i, rates ω' σ' s' i = ρ i.val)
    (hp : ∀ i ∈ passiveSet B (edge s), 0 ≤ ρ i.val)
    (hu : ∀ i ∈ passiveSet B (edge s), ρ i.val ≤ U * a^i.val.1)
    (hx : x ∈ d.box) (hy : y ∈ d'.box)
    (hR : d.R = rad a L r J) (hR' : d'.R = rad a L r J)
    (hD : 0 ≤ D) (hd : ∀ i ∈ passiveSet B (edge s),
      rad a L q J i.val.1 * ‖padded B (x s) i - padded B (y s') i‖ ≤ D) :
    Comparison β E T ε D ω ω' σ σ' x y s s' :=
  hm.compare hB hB' he hc hc' ρ hr hr' hp hu hx hy hR hR'
    (hm.weighted _ _ _ hD hd)

/-- Comparison of consecutive trial inputs. The slow increment and the
passive radii suffice even if the passive matching at this step was clipped. -/
theorem Moments.consecutive (hm : Moments a L r q U V M T ε J)
    (ha : 1 < a) (hV : 0 ≤ V) (hst : Step s t)
    (hc : Control M T (profile β E ω σ x s)) (hc' : Control M T (profile β E ω σ x t))
    (ρ : Label → ℝ)
    (hr : ∀ i, rates ω σ s i = ρ i.val)
    (hp : ∀ i ∈ passiveSet N (edge s), 0 ≤ ρ i.val)
    (hu : ∀ i ∈ passiveSet N (edge s), ρ i.val ≤ U * a^i.val.1)
    (hx : x ∈ d.box) (hR : d.R = rad a L r J)
    (hv : ∀ i : Mode N, i.val.1 < gen s →
      d.C * d.ρ (gen s) i.val ≤ V * (a^i.val.1 / a^(gen s))) :
    Comparison β E T ε (tol a J (gen s)) ω ω σ σ x x s t := by
  have ht (i : Mode N) : rates ω σ t i = ρ i.val := by
    rw [← hr i, rates, rates, gen, gen, hst.1]
  refine hm.compare le_rfl le_rfl hst.1 hc hc' ρ hr ht hp hu hx hx hR hR ?_
  simp only [padded_same]
  exact hm.adjacent ha hV hx hR hst hv

#print axioms Control.operator_diff
#print axioms trial_transfer_diff
#print axioms trial_control
#print axioms eventually_moments
#print axioms Moments.paired
#print axioms Moments.consecutive

end Kirchhoff.Gevrey.Duhamel
