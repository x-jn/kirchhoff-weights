module

public import Kirchhoff.Cascade.Directions
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Physical passive propagation from a normalized endpoint

The transfers T are the reduced determinant-one transfers. The scalar d
is damping times duration on each arc. The same formula works on both
passive intervals and automatically puts the inverse damping factor on
the past. No invertibility of any nonlinear path map is required.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Passive

open Cascade.Directions Cascade.Products Finset Real
open scoped RealInnerProductSpace InnerProduct

def cumulative (d : ℕ → ℝ) (s : ℕ) : ℝ := ∑ i ∈ range s, d i

def multiplier (d : ℕ → ℝ) (b s : ℕ) : ℝ :=
  exp (cumulative d b - cumulative d s)

def reduced (T : ℕ → Op) (b s : ℕ) (x : Plane) : Plane :=
  segment T b (s-b) (extend T b x s)

/-- The normalized physical solution with prescribed reduced product A
at the chosen inner endpoint. -/
def zeta (T : ℕ → Op) (d : ℕ → ℝ) (b : ℕ) (A : Op) (v : Plane) (s : ℕ) : Plane :=
  multiplier d b s • reduced T b s (axis A v)

def amplitude (v : Plane) (y : Pair) : ℝ := ⟪v, asPair.symm y⟫

/-- The passive output in the Euclidean coordinates of the band estimates. -/
def update (T : ℕ → Op) (d : ℕ → ℝ) (b : ℕ) (A : Op) (v : Plane) (y : Pair) (s : ℕ) :
    Plane :=
  amplitude v y • zeta T d b A v s

def physical (T : ℕ → Op) (d : ℕ → ℝ) (s : ℕ) : Op := exp (-d s) • T s

theorem physical_apply (T : ℕ → Op) (d : ℕ → ℝ) (s : ℕ) (x : Plane) :
    physical T d s x = exp (-d s) • T s x := rfl

variable {T : ℕ → Op} {d : ℕ → ℝ} {A : Op} {v x : Plane} {y : Pair} {b s : ℕ}

@[simp] theorem multiplier_self (d : ℕ → ℝ) (b : ℕ) : multiplier d b b = 1 := by
  simp [multiplier]

theorem multiplier_succ (d : ℕ → ℝ) (b s : ℕ) :
    multiplier d b (s+1) = exp (-d s) * multiplier d b s := by
  rw [multiplier, multiplier, cumulative, cumulative, cumulative, sum_range_succ, ← exp_add]
  congr 1
  ring

theorem past_multiplier (d : ℕ → ℝ) (hs : s ≤ b) :
    multiplier d b s = exp (∑ i ∈ Ico s b, d i) := by
  rw [multiplier, cumulative, cumulative, ← sum_range_add_sum_Ico _ hs, add_sub_cancel_left]

theorem future_multiplier (d : ℕ → ℝ) (hs : b ≤ s) :
    multiplier d b s = exp (-(∑ i ∈ Ico b s, d i)) := by
  rw [multiplier, cumulative, cumulative, ← sum_range_add_sum_Ico _ hs, sub_add_cancel_left]

theorem reduced_past (hs : s ≤ b) (T : ℕ → Op) (x : Plane) :
    reduced T b s x = extend T b x s := by
  rw [reduced, Nat.sub_eq_zero_of_le hs, segment_zero]
  rfl

theorem reduced_future (hs : b ≤ s) (T : ℕ → Op) (x : Plane) :
    reduced T b s x = segment T b (s-b) x := by
  rw [reduced, extend, Nat.sub_eq_zero_of_le hs, backwards_zero]
  rfl

theorem reduced_succ (hT : ∀ i, (T i).det = 1) (b s : ℕ) (x : Plane) :
    reduced T b (s+1) x = T s (reduced T b s x) := by
  by_cases h : s < b
  · rw [reduced_past h, reduced_past h.le, extend_step hT h]
  · have hs : b ≤ s := le_of_not_gt h
    rw [reduced_future (hs.trans (Nat.le_succ _)), reduced_future hs,
      show s+1-b = s-b+1 by omega, segment_succ, Nat.add_sub_of_le hs]
    rfl

@[simp] theorem zeta_endpoint (T : ℕ → Op) (d : ℕ → ℝ) (b : ℕ) (A : Op) (v : Plane) :
    zeta T d b A v b = axis A v := by
  rw [zeta, multiplier_self, one_smul, reduced_past le_rfl, extend_end]

theorem zeta_succ (hT : ∀ i, (T i).det = 1) (d : ℕ → ℝ) (b : ℕ) (A : Op)
    (v : Plane) (s : ℕ) :
    zeta T d b A v (s+1) = physical T d s (zeta T d b A v s) := by
  rw [zeta, zeta, multiplier_succ, reduced_succ hT, mul_smul, physical_apply, map_smul]

theorem update_succ (hT : ∀ i, (T i).det = 1) (d : ℕ → ℝ) (b : ℕ) (A : Op)
    (v : Plane) (y : Pair) (s : ℕ) :
    update T d b A v y (s+1) = physical T d s (update T d b A v y s) := by
  rw [update, update, zeta_succ hT, map_smul]

theorem update_endpoint (hA : A.det = 1) (hv : ‖v‖ = 1)
    (hy : asPair.symm y ∈ line A v) (T : ℕ → Op) (d : ℕ → ℝ) (b : ℕ) :
    update T d b A v y b = asPair.symm y := by
  rw [update, zeta_endpoint]
  exact ((mem_line_iff (pull_ne_zero hA hv)).mp hy).symm

theorem physical_injective (hT : ∀ i, (T i).det = 1) (d : ℕ → ℝ) (s : ℕ) :
    Function.Injective (physical T d s) := by
  intro x y h
  have hi : Function.Injective (T s) :=
    (show Function.LeftInverse (adjugate (T s)) (T s) from inv_apply (hT s)).injective
  have hh := congrArg (fun z : Plane => (exp (-d s))⁻¹ • z) h
  simp only [physical_apply, inv_smul_smul₀ (exp_pos _).ne'] at hh
  exact hi hh

/-- Matching at either endpoint propagates through the entire interval. -/
theorem propagate_iff (hT : ∀ i, (T i).det = 1) {l r : ℕ} (hlr : l ≤ r)
    {z z' : ℕ → Plane}
    (hz : ∀ i, l ≤ i → i < r → z (i+1) = physical T d i (z i))
    (hz' : ∀ i, l ≤ i → i < r → z' (i+1) = physical T d i (z' i)) :
    z l = z' l ↔ z r = z' r := by
  induction r, hlr using Nat.le_induction with
  | base => exact Iff.rfl
  | succ r hlr ih =>
    rw [hz r hlr (Nat.lt_succ_self _), hz' r hlr (Nat.lt_succ_self _),
      (physical_injective hT d r).eq_iff]
    exact ih (fun i hi hr => hz i hi (Nat.lt_succ_of_lt hr))
      (fun i hi hr => hz' i hi (Nat.lt_succ_of_lt hr))

/-- Subtracting the amplitudes in Step 5 uses this formula for the old orbit. -/
theorem recover (hT : ∀ i, (T i).det = 1) (hA : A.det = 1) (hv : ‖v‖ = 1)
    (hy : asPair.symm y ∈ line A v) {z : ℕ → Plane} (hb : z b = asPair.symm y)
    (hz : ∀ i, min s b ≤ i → i < max s b → z (i+1) = physical T d i (z i)) :
    z s = update T d b A v y s := by
  have he : z b = update T d b A v y b := hb.trans (update_endpoint hA hv hy T d b).symm
  have hn := propagate_iff hT (min_le_max (a := s) (b := b)) hz
    (z' := update T d b A v y) (fun i _ _ => update_succ hT d b A v y i)
  rcases le_total s b with h|h
  · rw [min_eq_left h, max_eq_right h] at hn
    exact hn.mpr he
  · rw [min_eq_right h, max_eq_left h] at hn
    exact hn.mp he

section Continuity

variable {X : Type*} [TopologicalSpace X]
  {F : X → ℕ → Op} {D : X → ℕ → ℝ} {P : X → Op} {Y : X → Pair}

theorem continuous_multiplier (hd : ∀ i, Continuous fun x => D x i) (b s : ℕ) :
    Continuous fun x => multiplier (D x) b s := by
  have hc (n : ℕ) : Continuous fun x => cumulative (D x) n :=
    continuous_finsetSum _ fun i _ => hd i
  exact ((hc b).sub (hc s)).rexp

theorem continuous_zeta (hT : ∀ i, Continuous fun x => F x i)
    (hd : ∀ i, Continuous fun x => D x i) (hP : Continuous P)
    (hA : ∀ x, (P x).det = 1) (hv : ‖v‖ = 1) (b s : ℕ) :
    Continuous fun x => zeta (F x) (D x) b (P x) v s :=
  (continuous_multiplier hd b s).smul
    ((Cascade.Directions.continuous_segment hT b (s-b)).clm_apply
      (continuous_extend hT
        (continuous_axis hP continuous_const (fun x => pull_ne_zero (hA x) hv)) b s))

theorem continuous_update (hT : ∀ i, Continuous fun x => F x i)
    (hd : ∀ i, Continuous fun x => D x i) (hP : Continuous P)
    (hA : ∀ x, (P x).det = 1) (hv : ‖v‖ = 1) (hY : Continuous Y) (b s : ℕ) :
    Continuous fun x => update (F x) (D x) b (P x) v (Y x) s := by
  have hc : Continuous fun x => amplitude v (Y x) :=
    (continuous_const (y := v)).inner (asPair.symm.continuous.comp hY)
  exact hc.smul (continuous_zeta hT hd hP hA hv b s)

end Continuity

end Kirchhoff.Unified.Stage.Passive

