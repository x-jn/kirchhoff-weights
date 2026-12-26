module

public import Unified.ForecastPath
public import Weights.PhasePrepared
public import Kirchhoff.Gevrey.MovingProductData

@[expose] public section

/-!
# Transfer arrays of the proposed new edge

The old orbit is copied verbatim through the last step before the
common middle. The new returns use the actual parameter of each trial,
and the flight uses its terminal prefix parameter. All later steps are
free inputs, since no new test sees past the flight.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Weights.Phase Finset
open Forecast (Parameter Window)
open scoped Classical

/-- Forward ideal transfers for one label at one edge. Frequencies
are fixed throughout the proposed window. -/
structure Cell where
  period : Parameter → Op
  arc : ℕ → Parameter → Op
  flight : Parameter → Op

/-- Local analytic estimates in the parameter ball. The extra error
ζ allows the active and spectator frequencies to differ from their
nominal values. Only the period needs a two-point estimate. -/
structure Controlled (f : Cell) (d : HalfStay.Data) (p : Parameter) (R C q ζ : ℝ) : Prop where
  period : ∀ u, ‖u-p‖ ≤ R → (f.period u).det = 1 ∧
    ‖f.period u - d.U‖ ≤ C * (‖u-p‖ + ζ)
  arc : ∀ u, ‖u-p‖ ≤ R → ∀ k, (f.arc k u).det = 1 ∧
    ‖f.arc k u - adjugate (d.A k)‖ ≤ C * (‖u-p‖ + ζ)
  flight : ∀ u, ‖u-p‖ ≤ R → ‖f.flight u - d.flight‖ ≤ C * (‖u-p‖ + ζ)
  lip : ∀ u, ‖u-p‖ ≤ R → ∀ v, ‖v-p‖ ≤ R →
    ‖f.period u - f.period v‖ ≤ C * ‖u-v‖
  tail : ∀ u, ‖u-p‖ ≤ R → ∀ k, ‖f.arc k u - f.period u‖ ≤ C * q^k

variable {f : Cell} {d : HalfStay.Data} {p : Parameter}
    {R C q ζ g V ε : ℝ} {A W B s n j : ℕ} {u : ℕ → Parameter}
    {v : ℕ → ℕ → Parameter}

/-- Chronological variation of the genuine period sequence follows
from the forecast along any one of its candidate prefixes. -/
theorem Controlled.moving (h : Controlled f d p R C q ζ) (hc : 0 ≤ C)
    (hw : Window A W B p g V ε u v) (he : ε ≤ R) (hn : n ∈ Icc A (A+W)) :
    Gevrey.MovingProduct.variation (fun j => f.period (u j)) 0 n ≤ C * V := by
  have hn' := mem_Icc.mp hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw.total n hn (n-1) (by omega)) hc)
  rw [Gevrey.MovingProduct.variation,Forecast.variation,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have := mem_range.mp hj
  rw [zero_add,hw.shared _ _ (by omega),hw.shared _ _ (by omega),norm_sub_rev]
  exact h.lip _ ((hw.close _ (by omega)).trans he) _ ((hw.close _ (by omega)).trans he)

/-- Position arguments of post use the original chronological index. -/
def path (s : ℕ) (U : Label → ℕ → Op) (F : Label → Cell)
    (v : ℕ → ℕ → Parameter) (post : ℕ → Label → ℕ → Op)
    (n : ℕ) (i : Label) (t : ℕ) : Op :=
  if t < s then U i t
  else if t < s+n then (F i).arc (s+n-(t+1)) (v n (t-s))
  else if t = s+n then (F i).flight (v n n)
  else post n i t

variable {U : Label → ℕ → Op} {F : Label → Cell} {post : ℕ → Label → ℕ → Op}
    {i : Label}

theorem path_before (hj : j < s) : path s U F v post n i j = U i j :=
  ite_eq_left hj

theorem path_arc (hw : Window A W B p g V ε u v) (hj : j < n) :
    path s U F v post n i (s+n-(j+1)) = (F i).arc j (u (n-(j+1))) := by
  rw [path,ite_eq_right (by omega),ite_eq_left (by omega),
    show s+n-(s+n-(j+1)+1) = j by omega,show s+n-(j+1)-s = n-(j+1) by omega,
    hw.shared _ _ (by omega)]

theorem path_flight (hw : Window A W B p g V ε u v) :
    path s U F v post n i (s+n) = (F i).flight (u n) := by
  rw [path,ite_eq_right (by omega),ite_eq_right (lt_irrefl _),ite_eq_left rfl,
    hw.shared n n le_rfl]

theorem path_after (hj : s+n < j) : path s U F v post n i j = post n i j := by
  rw [path,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

variable {K M : ℕ} {S H : ℕ → ℝ} {e : ℕ → ℕ}

/-- Uniformly, even counting adjacent tests, there are fewer new
tests than possible integers. -/
theorem budget (S H : ℕ → ℝ) (K M : ℕ) (E : Label → ℕ → Prop) :
    (window S H K M).card = width K + 1 ∧
    (fresh K M E).card ≤ 2*(2*K+1) ∧
    (fresh K M E).card < (window S H K M).card := by
  have hc : (window S H K M).card = width K + 1 := by
    rw [window,Nat.card_Icc]
    omega
  refine ⟨hc,fresh_card ..,?_⟩
  rw [hc,width]
  have := fresh_card K M E
  omega

theorem scheduled_count (e : ℕ → ℕ) (hn : n ∈ window S H K M) :
    outgoing S H (schedule S H e M n) M = n := by
  rw [outgoing,schedule,propose,Function.update_self]
  exact Nat.add_sub_of_le (mem_Icc.mp hn).1

end Kirchhoff.Unified.Select
