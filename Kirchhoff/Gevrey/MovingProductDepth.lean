module

public import Kirchhoff.Gevrey.MovingProductArcs
public import Kirchhoff.Gevrey.MovingSpectrumBounds

@[expose] public section

/-!
# Bounded subproducts and replacement beyond an intermediate cut

The cutoff can be chosen once to bound all subproducts, since the
remaining shallow piece has bounded length. Approximations then use
arbitrarily deep cutoffs without changing this global bound.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MovingProduct

open Cascade Cascade.Products Cascade.HalfStay Cascade.Directions
open Cascade.BandTransport MovingSpectrum Finset Filter
open scoped Topology Classical

variable {ι : Type*} {l : Filter ι} {H : ι → Half} {d : Data} {U : Op} {δ C q : ℝ}

/-- Multiplicative notation allows the angle sums and the hyperbolic
products to be treated by one telescoping identity. -/
def arg (W : Op) := Multiplicative.ofAdd (Elliptic.angle W)
def rotation (W : Op) (s : Multiplicative ℝ) := Elliptic.turn (Elliptic.J W) s.toAdd
def ratio (W : Op) : ℝ := (root W)⁻¹ ^ 2

theorem ell_chart (h : EllipticBox U δ C) :
    Chart U δ C (fun _ => True) arg rotation :=
  ⟨h.radius,h.one,trivial,fun _ _ _ _ => trivial,fun _ => trivial,
    fun W => Elliptic.turn_zero _, by
      intro W hw hu
      rw [h.divisor hw, inv_one, one_smul]
      exact h.step hw hu,
    fun hw hu t s => h.mul hw hu t.toAdd s.toAdd,
    fun hw t _ => h.bound hw t.toAdd, fun hw hv t _ => h.lip hw hv t.toAdd⟩

theorem hyp_chart (h : HyperbolicBox U δ C q) :
    Chart U δ C (fun t => t ∈ Set.Icc (0 : ℝ) 1) ratio MovingSpectrum.split := by
  refine ⟨h.radius,h.one,⟨zero_le_one,le_rfl⟩, ?_, ?_, split_one, ?_, ?_, ?_, ?_⟩
  · exact fun t s ht hs => ⟨mul_nonneg ht.1 hs.1, (mul_le_of_le_one_left hs.1 ht.2).trans hs.2⟩
  · exact fun hw => ⟨sq_nonneg _, (h.factor hw).trans h.lt.le⟩
  · exact fun hw hu => h.step hw hu
  · exact fun hw hu => h.mul hw hu
  · exact fun hw => h.bound hw
  · exact fun hw hv => h.lip hw hv

def tail (d : Data) (z : ℕ × Half) :=
  segment (z.2.factors d) z.1 (z.2.count - z.1)

def shallow (d : Data) (z : ℕ × Half) :=
  segment (z.2.factors d) 0 z.1

def sampleAt (H : ι → Half) (z : ℕ × ι) := (z.1,H z.2)

def budget (d : Data) (C : ℝ) (z : ℕ × Half) :=
  ∑ j ∈ range (z.2.count - z.1), cost (z.2.factors d) (z.2.W d) C (z.1+j)

def param {S : Type*} [Monoid S] (x : Op → S) (d : Data) (z : ℕ × Half) :=
  segment (x ∘ z.2.W d) z.1 (z.2.count - z.1)

namespace Family

variable (h : Family l d H)

section

variable {S : Type*} [Monoid S] {ok : S → Prop} {x : Op → S} {F : Op → S → Op}
  (p : Chart d.target δ C ok x F)

include h p

theorem deep_bound :
    ∀ᶠ z in deep l,
      (∀ r k, z.1 ≤ r → r+k ≤ (H z.2).count →
        ‖segment ((H z.2).factors d) r k‖ ≤ 2*C) ∧
      ‖tail d (sampleAt H z) - F d.target (param x d (sampleAt H z))‖ ≤
        2*C * budget d C (sampleAt H z) := by
  have hc := zero_lt_one.trans_le p.one
  filter_upwards [h.depth_le, (deep_snd l).eventually h.detW,
    (deep_snd l).eventually (h.closeW p.radius),
    (h.cost_limit hc).eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
    with z hz hd hw he
  obtain ⟨hb,ha⟩ := p.estimate hw hd he
  rw [Nat.add_sub_of_le hz] at hb ha
  have hf : (H z.2).W d (H z.2).count = d.target := by simp [Half.W]
  rw [hf] at ha
  exact ⟨hb,ha⟩

theorem replacement :
    Tendsto (fun z => tail d (sampleAt H z) - F d.target (param x d (sampleAt H z)))
      (deep l) (𝓝 0) := by
  have ht := (h.cost_limit (zero_lt_one.trans_le p.one)).const_mul (2*C)
  rw [mul_zero] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _) ((h.deep_bound p).mono fun _ he => he.2)

end


private theorem short_bound {h₀ : Half} {r k : ℕ} {B : ℝ}
    (hB : 1 ≤ B) (ha : ∀ j < h₀.count, ‖h₀.A j‖ ≤ B) (hk : r+k ≤ h₀.count) :
    ‖segment (h₀.factors d) r k‖ ≤ B^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb : ‖h₀.factors d (r+k)‖ ≤ B := by
      rw [Half.factors, scaled, norm_smul, Real.norm_eq_abs, abs_inv]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (inv_le_one_of_one_le₀ (h₀.g_one d _))).trans (ha _ (by omega))
    rw [segment_succ, pow_succ']
    exact (norm_mul_le ..).trans (mul_le_mul hb (ih (by omega)) (norm_nonneg _)
      (zero_le_one.trans hB))

include h

theorem interior_bounded :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ i in l, ∀ r k, r+k ≤ (H i).count →
      ‖segment ((H i).factors d) r k‖ ≤ B := by
  have hc : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ z in deep l,
      ∀ r k, z.1 ≤ r → r+k ≤ (H z.2).count → ‖segment ((H z.2).factors d) r k‖ ≤ 2*C := by
    by_cases hh : d.hyper
    · obtain ⟨δ,C,q,hc⟩ := hyperbolic_box
        (show 2 < |Elliptic.tr d.target| by rw [h.valid.target_trace]; exact hh)
      exact ⟨C, hc.one, (h.deep_bound (hyp_chart hc)).mono fun _ ht => ht.1⟩
    · obtain ⟨δ,C,hc⟩ := elliptic_box
        (show |Elliptic.tr d.target| < 2 by rw [h.valid.target_trace]; exact (h.valid.elliptic hh).elliptic)
      exact ⟨C, hc.one, (h.deep_bound (ell_chart hc)).mono fun _ ht => ht.1⟩
  obtain ⟨C,hC,hc⟩ := hc
  obtain ⟨D,hD⟩ := (eventually_curry_iff.mp hc).exists
  obtain ⟨B,hB,_,_,ha⟩ := h.bounds
  have h₁ : 1 ≤ 2*C := by linarith
  have h₂ := one_le_pow₀ hB (n := D)
  refine ⟨2*C * B^D, one_le_mul_of_one_le_of_one_le h₁ h₂, ?_⟩
  filter_upwards [hD,ha] with i hb hi r k hk
  by_cases hr : D ≤ r
  · exact (hb r k hr hk).trans (le_mul_of_one_le_right (by linarith) h₂)
  by_cases hj : r+k ≤ D
  · exact (short_bound hB hi hk).trans ((pow_le_pow_right₀ hB (show k ≤ D by omega)).trans
      (le_mul_of_one_le_left (zero_le_one.trans h₂) h₁))
  rw [show k = D-r+(r+k-D) by omega, segment_add, Nat.add_sub_of_le (by omega : r ≤ D)]
  exact (norm_mul_le ..).trans (mul_le_mul (hb D (r+k-D) le_rfl (by omega))
    ((short_bound hB hi (by omega : r+(D-r) ≤ (H i).count)).trans
      (pow_le_pow_right₀ hB (Nat.sub_le _ _))) (norm_nonneg _) (by linarith))

/-- Every partial product of the chronological return list and its attached
flight is bounded after division by the actual positive multipliers. -/
theorem bounded : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in l, ((H i).arcs d).Bounded C := by
  obtain ⟨C,hC,hb⟩ := h.interior_bounded
  let D := ‖d.flight‖ + 1
  have hd : 1 ≤ D := by unfold D; linarith [norm_nonneg d.flight]
  have hf : ∀ᶠ i in l, d.out → ‖(H i).flight‖ ≤ D := by
    by_cases ho : d.out
    · have ht := (h.flight ho).norm.eventually
        (ge_mem_nhds (show ‖d.flight‖ < D by unfold D; linarith))
      exact ht.mono fun _ hi _ => hi
    · exact Eventually.of_forall fun _ h' => (ho h').elim
  refine ⟨D*C, one_le_mul_of_one_le_of_one_le hd hC, ?_⟩
  filter_upwards [hb,hf] with i hi hf'
  exact (H i).arcs_bounded d hC hd hi hf'

end Family
end Kirchhoff.Gevrey.MovingProduct
