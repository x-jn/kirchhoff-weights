module

public import Kirchhoff.Gevrey.TraceReverseTime
public import Kirchhoff.Gevrey.ScaleTrace

@[expose] public section

/-!
# Uniform terminal lower bounds for individual finite packets

An interval of K+2 generations covers the near region of both labels.
Beyond its end the observed signed transfer bound runs from the final
state back to this common mark. The estimate is uniform in the finite
endpoint N, with no compatibility assumption between consecutive N.
-/

noncomputable section
namespace Kirchhoff.Gevrey

open Real Filter Finset Duration
open FixedTerminal (Approximation)
open Cascade.Trial.ArcTable (fixedUpper)
open Terminal (packet)

variable {β E a : ℝ} {L : Shift} {R u U ξ : ℝ} {J W K j l n N : ℕ} {P : Approximation β E}

namespace TraceReverse

open Scale

/-- A single exponential absorbs both the frequency factor for the second
slot of the packet and the conversion of norms at the terminal point. -/
theorem tail (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (hξ : 0 < ξ) (hfar : FiniteFar P (H a L J) K ξ)
    (hj : j+K+2 < N) (hn : n ∈ packet P.slot j) :
    mass P N n (start (P.d N) (j+K+2)) ≤ exp ((1+4*ξ*a) * H a L J j) *
      mass P N n (start (P.d N) N) := by
  obtain ⟨l,hl,hm⟩ := hfar N j hj n hn
  have hh := (H_mono ha hL hg J (show l ≤ j+1 by omega)).trans (H_next ha hL hg hJ j)
  apply (far_square hm).trans
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg P N n _)
  rw [exp_le_exp]
  linarith only [H_one_le ha hL hg hJ j,mul_le_mul_of_nonneg_left hh hξ.le]

def price (a u U ξ : ℝ) (K W : ℕ) :=
  ((K+2 : ℕ) : ℝ) * rate a u U W + (1+4*ξ*a)

theorem price_pos (ha : 1 < a) (hu : 0 < u) (hU : 0 < U)
    (hξ : 0 < ξ) (K W : ℕ) : 0 < price a u U ξ K W := by
  have := zero_lt_one.trans ha
  have := rate_pos ha hu hU W
  unfold price
  positivity

theorem compare (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (hR : 0 < R) (hu : 0 < u) (hU : 0 < U) (hξ : 0 < ξ)
    (hhi : P.hi = fixedUpper (H a L J) W a R u)
    (hf : freq n ≤ U * (R * a^j)) (hfar : FiniteFar P (H a L J) K ξ)
    (hj : j+K+2 < N) (hn : n ∈ packet P.slot j) :
    mass P N n (start (P.d N) j) ≤ exp (price a u U ξ K W * H a L J j) *
      mass P N n (start (P.d N) N) := by
  have h := near ha hL hg hJ hR hu hU hhi hf (show j+(K+2) ≤ N by omega)
  rw [← Nat.add_assoc] at h
  apply h.trans
  rw [price,add_mul,exp_add,mul_assoc (exp _) (exp _)]
  exact mul_le_mul_of_nonneg_left (tail ha hL hg hJ hξ hfar hj hn) (exp_pos _).le

theorem packet_lower (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (hR : 0 < R) (hu : 0 < u) (hU : 0 < U) (hξ : 0 < ξ)
    (hhi : P.hi = fixedUpper (H a L J) W a R u)
    (hf : ∀ j n, n ∈ packet P.slot j → freq n ≤ U * (R * a^j))
    (hfar : FiniteFar P (H a L J) K ξ) (hj : j+K+2 < N) :
    E/2 ≤ exp (price a u U ξ K W * H a L J j) *
      (∑ n ∈ packet P.slot j, (P.X N (start (P.d N) N) n ^ 2 + P.V N (start (P.d N) N) n ^ 2)) := by
  apply (active P (show j < N by omega)).trans
  rw [Finset.mul_sum]
  exact sum_le_sum (fun n hn => compare ha hL hg hJ hR hu hU hξ hhi (hf j n hn) hfar hj hn)

end TraceReverse

namespace Scale

/-- Each fixed packet retains a strictly positive lower bound on its
energy all the way to the finite terminal mark, with a uniform exponent. -/
theorem finite_lower (P : Approximation β E)
    (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (hR : 0 < R) (hu : 0 < u) (hU : 0 < U) (hξ : 0 < ξ)
    (hhi : P.hi = fixedUpper (H a L J) W a R u)
    (hf : ∀ j n, n ∈ packet P.slot j → freq n ≤ U * (R * a^j))
    (hfar : FiniteFar P (H a L J) K ξ) : FiniteLower P (H a L J) := by
  refine ⟨TraceReverse.price a u U ξ K W,TraceReverse.price_pos ha hu hU hξ K W,?_⟩
  intro j
  filter_upwards [eventually_gt_atTop (j+K+2)] with N hj
  exact TraceReverse.packet_lower ha hL hg hJ hR hu hU hξ hhi hf hfar hj

end Scale
end Kirchhoff.Gevrey

#print axioms Kirchhoff.Gevrey.TraceReverse.packet_lower
#print axioms Kirchhoff.Gevrey.Scale.finite_lower
