module

public import Kirchhoff.Gevrey.MeanTransferTrial
public import Kirchhoff.Gevrey.ScaleTol

@[expose] public section

/-!
# Observed variations on a capped fixed point

This interface contains neither a moving reference nor an assumption about
unmatched trial tables. Each estimate concerns only the observed coefficient
on a finite list of actual arcs. There is no jump cost at a generation
boundary, because the transfer bounds there use Euclidean length.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MeanTransfer.Raw

open Real Set Finset Filter Averaging Cascade Trial
open Gluing (Pair)
open scoped Topology

variable {V M a : ℝ} {X : Shift} {J : ℝ} {N j first n : ℕ} {w : ℕ → ℕ} {F : ℕ → ℝ}
  {μ β E L D b : ℝ} {ι : Type*} [Fintype ι] {U : ℕ → Far.Arc ι}
  {i : ι} {y : ℕ → Pair}

def mean (U : ℕ → Far.Arc ι) (b : ℝ) (k : ℕ) := (segment (U k) b).mean

def increment (U : ℕ → Far.Arc ι) (b : ℝ) (k : ℕ) :=
  |mean U b (k+1) - mean U b k|

def jump (U : ℕ → Far.Arc ι) (b : ℝ) (k : ℕ) :=
  |(U (k+1)).coeffAt b 0 - (U k).coeffAt b (U k).T|

/-- The integrand F measures a single join between consecutive steps. -/
def Cap (N : ℕ) (w : ℕ → ℕ) (F : ℕ → ℝ) (V : ℝ) : Prop :=
  ∀ j < N, (∑ k ∈ range (Path.count w j - 1), F (Path.cut w j + k)) ≤ V

theorem Cap.subsum (h : Cap N w F V)
    (hp : Path.Piece N w j first n) (hf : ∀ t, 0 ≤ F t) :
    (∑ k ∈ range n, F (first+k)) ≤ V := by
  let r := first - Path.cut w j
  have hl := hp.left
  have hu := hp.right
  have he := Path.cut_add_count w j
  have hsub : Finset.Ico r (r+n) ⊆ range (Path.count w j-1) := by
    intro i hi
    obtain ⟨_,hi'⟩ := mem_Ico.mp hi
    unfold r at hi'
    exact mem_range.mpr (by omega)
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun k => F (Path.cut w j + k)) hsub
    (fun k _ _ => hf _)
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at hs
  simpa only [r,← Nat.add_assoc,Nat.add_sub_of_le hl] using hs.trans (h j hp.generation)

theorem Cap.means (h : Cap N w (increment U b) V) (hp : Path.Piece N w j first n) :
    variation (fun k => mean U b (first+k)) n ≤ V := by
  simpa only [variation, increment, Nat.add_assoc] using h.subsum hp (fun _ => abs_nonneg _)

theorem Cap.jumps (h : Cap N w (jump U b) V) (hp : Path.Piece N w j first n)
    (i : ι) (y : ℕ → Pair) :
    Far.Motion.totalJump (Far.along U b i y first) n ≤ V := by
  simpa only [Far.Motion.totalJump,Far.Motion.jumpSize,Far.along,Far.Arc.motion,
    jump,Nat.add_assoc] using h.subsum hp (fun _ => abs_nonneg _)

theorem controlled_mono {u : Far.Motion} {m : ℝ}
    (h : Far.Motion.Controlled m u) (hm : m ≤ M) : Far.Motion.Controlled M u := by
  refine ⟨h.freq_pos,h.duration,?_,h.coeff,h.coeff',h.dx,h.dv⟩
  intro t ht
  have hh := h.bound t ht
  exact ⟨hh.one.trans hm,hh.pos,hh.upper.trans hm,hh.inverse.trans hm,
    hh.first.trans hm,hh.second.trans hm⟩

theorem along_controlled (hμ : 0 < μ) (hm : Far.Arc.control μ β E L ≤ M)
    (hv : ∀ k ≤ n, Far.Arc.Valid μ β E L D b (U (first+k)))
    (hy : ∀ k ≤ n, y (first+k+1) = (U (first+k)).action b i (y (first+k))) :
    Far.Motion.Chain M (Far.along U b i y first) n :=
  ⟨fun k hk => controlled_mono ((hv k hk).controlled hμ i _) hm,
    fun k hk => Far.along_join (hy k hk.le)⟩

theorem clock_lower (ha : 1 < a) (hx : 0 < X.x)
    (hj : FarSum.profileFactor a X ≤ J) (l : ℕ) :
    J * (1 + l * (√a-1)) ≤ Path.H a J X l := by
  have ht := FarSum.profile_clock ha hx hj
  have hw := FarSum.profile_weight ha hx
  have hb := one_add_mul_sub_le_pow (show -1 ≤ √a by linarith [Real.sqrt_nonneg a]) l
  rw [FarSum.sqrt_pow hw.a_pos.le l] at hb
  exact (mul_le_mul_of_nonneg_left hb ht.J_pos.le).trans
    ((ht.sqrt_bound hw l).trans (mul_le_of_le_one_left (ht.positive hw l).le
      ((div_le_one ht.J_pos).mpr hj)))

theorem eventual_factor (a : ℝ) (X : Shift) (W : ℝ) :
    ∀ᶠ J : ℕ in atTop, W * FarSum.profileFactor a X ≤ (J : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)

/-- A per-step estimate on joins within each generation suffices. -/
theorem cap_of_steps {C : ℝ} (hc : 0 ≤ C)
    (hstep : ∀ j < N, ∀ k, Path.cut w j ≤ k → k+1 < Path.cut w (j+1) → F k ≤ C * (1:ℝ) /
      (Path.count w j : ℝ)) :
    Cap N w F C := by
  intro j hj
  have hp := Path.count_pos w j
  have hm : 0 < (Path.count w j : ℝ) := by exact_mod_cast hp
  have he := Path.cut_add_count w j
  calc
    _ ≤ ∑ _k ∈ range (Path.count w j-1), C * 1 / (Path.count w j : ℝ) := by
      apply sum_le_sum
      intro k hk
      have := mem_range.mp hk
      exact hstep j hj _ (by omega) (by omega)
    _ ≤ (Path.count w j : ℝ) * (C * 1 / (Path.count w j : ℝ)) := by
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) (by positivity)
    _ = _ := by field_simp

end Kirchhoff.Gevrey.MeanTransfer.Raw

#print axioms Kirchhoff.Gevrey.MeanTransfer.Raw.Cap.means
#print axioms Kirchhoff.Gevrey.MeanTransfer.Raw.Cap.jumps
