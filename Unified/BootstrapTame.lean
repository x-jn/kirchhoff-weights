module

public import Unified.BootstrapEstimate
public import Unified.BootstrapReadings

@[expose] public section

/-!
# The tame-path sum for all readings of an orbit

The last reading of an interior edge charges the switch to the next
reading, and the global final reading has no successor. Every reading
pays the pure radius, including both readings of an interior middle.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Weights.Inverse Cascade.UniformInverse
open Damping.Waits Finset Filter Real
open scoped Topology

variable {K : Type} {S : K → Type} [∀ k, Fintype (S k)] {M W : ℕ}
    {m : Layout K (Fin M)} {I : ∀ k, S k} {E : Type} [PseudoMetricSpace E]
    {a R α μ L J D V η : ℝ} {U S₀ H₀ : ℕ → ℝ} {p : ℕ → ℕ}
    {kind : Fin M → K}

def stepTime (m : Layout K (Fin M)) (e : Fin M) (i : Times m e)
    (hi : i.val < (m.right e:ℤ)+1) : Times m e :=
  ⟨i.val+1, i.property.1.trans (by omega), by omega⟩

def change (q : Parameters m E) (x : Reading m) : ℝ :=
  if hi : x.2.val < (m.right x.1:ℤ)+1 then
    dist (q x.1 x.2) (q x.1 (stepTime m x.1 x.2 hi))
  else if he : x.1.val+1 < M then
    dist (q x.1 x.2) (q ⟨x.1.val+1,he⟩ (first _ _))
  else 0

def tameSum (w : Fin M → ℤ → ℝ) (q : Parameters m E)
    (Y Y₀ : m.States S) : ℝ :=
  ∑ x : Reading m, (‖Y x.1 x.2 - Y₀ x.1 x.2‖ + w x.1 x.2.val + change q x)

omit [∀ k, Fintype (S k)] in
theorem change_le (h : Schedule a R U S₀ H₀)
    (hα : 0 ≤ α) (hJ : 0 ≤ J) (hV : 0 ≤ V) (hη : 0 ≤ η)
    (htr : Truncation a R 0 α η U S₀) (q : Parameters (layout kind S₀ H₀ p) E)
    (hj : SwitchDrift q α J)
    (hd : EdgeDrift q (pureWeight (layout kind S₀ H₀ p) a R U S₀ H₀ p) V)
    (x : Reading (layout kind S₀ H₀ p)) :
    change q x ≤ radius a R U S₀ H₀ p (index x) * (V + J*η) := by
  let n := layout kind S₀ H₀ p
  have hw := (h.radius_pos p (index x)).le
  rcases x with ⟨e,i⟩
  unfold change
  split
  next hi =>
    exact (hd e i (stepTime n e i hi) rfl).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hJ hη)) hw)
  next hi =>
    have hhi : i.val ≤ (n.right e:ℤ)+1 := i.property.2
    change ¬ i.val < (n.right e:ℤ)+1 at hi
    have heq : i = last (n.left e) (n.right e) :=
      Subtype.ext (le_antisymm hhi (le_of_not_gt hi))
    subst i
    split
    next he =>
      let f : Fin M := ⟨e.val+1,he⟩
      have hu := hj e f rfl
      have hl := (incoming_bounds h.Sle h.Smono h.Hmono h.upper
        (j := (e.val+1)/4) (m := e.val+1) (by omega) (by omega)).1
      have he' : exp (-(2*α) * (n.right e:ℝ)) ≤ η * err U R a ((e.val+1)/4) := by
        refine (exp_le hα (by linarith : α ≤ 2*α)
          (zero_le_one.trans (h.Sle _)) hl).trans ?_
        simpa only [sub_zero] using htr ((e.val+1)/4)
      have hs : node n e ((n.right e:ℤ)+1) = middle S₀ H₀ p (e.val+1) :=
        (layout_fits kind S₀ H₀ p).node_last_eq e
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hV) hw)
      have heq : radius a R U S₀ H₀ p (node n e ((n.right e:ℤ)+1)) =
          err U R a ((e.val+1)/4) := by rw [hs,radius,nodeGen_middle]
      exact (hu.trans (mul_le_mul_of_nonneg_left he' hJ)).trans_eq
        (by rw [← heq]; unfold index last; ring)
    next _ => exact mul_nonneg hw (by positivity)

def tameFactor (W : ℕ) (D V J η : ℝ) := 2 * count W * (D+1+(V+J*η))

/-- The sum in the definition of tameness, with a constant independent
of the number of stages and of all admissible integer choices. -/
theorem tame_bound (h : Scale a R α μ L J D U S₀ H₀) (hp : Allowed S₀ H₀ W p)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hV : 0 ≤ V) (hJ : 0 ≤ J)
    {q : Parameters (layout kind S₀ H₀ p) E} {Y Y₀ : (layout kind S₀ H₀ p).States S}
    (hj : SwitchDrift q α J)
    (hd : EdgeDrift q (pureWeight (layout kind S₀ H₀ p) a R U S₀ H₀ p) V)
    (hy : NodeBound (layout kind S₀ H₀ p) I α
      (pureWeight (layout kind S₀ H₀ p) a R U S₀ H₀ p) (Y-Y₀) D) :
    tameSum (pureWeight (layout kind S₀ H₀ p) a R U S₀ H₀ p) q Y Y₀ ≤
      tameFactor W D V J (allowance L J) * total a R U H₀ := by
  let n := layout kind S₀ H₀ p
  let w := radius a R U S₀ H₀ p
  have hη := allowance_pos hL hJ
  let b := D+1+(V+J * allowance L J)
  have hb : 0 ≤ b := by unfold b; positivity
  refine le_trans (b := ∑ x : Reading n, w (index x) * b) ?_ ?_
  · apply sum_le_sum
    intro x _
    have hs := (h.radius_pos p (index x)).le
    have hu : ‖Y x.1 x.2 - Y₀ x.1 x.2‖ ≤ w (index x) * D := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hs hD)).mpr
      intro j
      exact (hy x.1 x.2 j).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hs (Profile.weight_le h.rate.le _ _ _)) hD)
    exact (add_le_add (add_le_add hu le_rfl)
      (change_le h.toSchedule h.rate.le hJ hV hη.le h.internal q hj hd x)).trans_eq
        (by unfold b w index pureWeight; ring)
  · rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right
      (sum_radius_readings h.toSchedule hp (layout_fits kind S₀ H₀ p) univ) hb).trans_eq
      (by unfold b tameFactor; ring)

theorem tame_tendsto {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} (h : Family a 𝒰 𝒮 ℋ)
    (W : ℕ) (D V J η : ℝ) :
    Tendsto (fun R => tameFactor W D V J η * total a R (𝒰 R) (ℋ R)) atTop (𝓝 0) := by
  simpa only [mul_zero] using h.total_tendsto.const_mul (tameFactor W D V J η)

end Kirchhoff.Unified.Stage.Bootstrap
