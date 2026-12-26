module

public import Kirchhoff.Gevrey.StationaryOrbitGreen
public import Kirchhoff.Gevrey.StationaryOrbitTails

@[expose] public section

/-!
# Stationarity on both physical halves of each edge

The same tolerance from the hyperbolic Green estimate works at every
mark. Only one depth and one scale threshold are chosen for that
tolerance. All later estimates are uniform in the finite table.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Stationary

open Cascade Cascade.Trial Filter Real Finset Scale

variable {B : Box} {K : ℕ} {p : Pattern B K} {θ C G : ℝ} {D : ℕ}

def track (o : Orbit p) (e : Fin (4*o.N)) (out : Bool) (i : ℕ) :=
  inner o (atNode o.w e out i)

def Deep (o : Orbit p) (D : ℕ) (θ : ℝ) : Prop :=
  ∀ s t u : Node o.N o.w, Step s t → Step t u → chart s = chart t → chart t = chart u →
    D ≤ Trial.depth s → D ≤ Trial.depth t → D ≤ Trial.depth u →
    ‖(inner o u - inner o t) - period o s (inner o t - inner o s)‖ ≤ θ * activeCost o s t

theorem Deep.error (o : Orbit p) (ht : Tails p C) (h : Deep o D θ)
    (hθ : 0 < θ) (hθ' : θ ≤ 1)
    {s t u : Node o.N o.w} (hs : Step s t) (hu : Step t u)
    (hc : chart s = chart t) (hc' : chart t = chart u)
    (hd : D ≤ min (Trial.depth s) (Trial.depth t))
    (hd' : D ≤ min (Trial.depth t) (Trial.depth u)) :
    ‖(inner o u - inner o t) - period o s (inner o t - inner o s)‖ ≤
      θ * ‖inner o t - inner o s‖ + 2*(C+1) *
        (fade B.α (min (min (Trial.depth s) (Trial.depth t))
          (min (Trial.depth t) (Trial.depth u))) + B.tol o.J (gen s)) := by
  apply (h s t u hs hu hc hc' (by omega) (by omega) (by omega)).trans
  let d := min (min (Trial.depth s) (Trial.depth t)) (min (Trial.depth t) (Trial.depth u))
  have hcost := ht.cost o hs.1 hc (D := d) (by unfold d; omega) (by unfold d; omega)
  apply (mul_le_mul_of_nonneg_left hcost hθ.le).trans
  have hC := ht.nonneg
  have hpos := (tol_pos B.ha₀ o.J (gen s)).le
  change 0 ≤ B.tol o.J (gen s) at hpos
  have hp : 0 ≤ 2*(C+1)*fade B.α d := by have := fade_pos B.α d; positivity
  change θ * (_ + 2*(C+1)*fade B.α d + _) ≤ _ + 2*(C+1)*(fade B.α d + _)
  linarith only [mul_le_of_le_one_left hp hθ', mul_le_of_le_one_left hpos hθ',
    hpos, mul_nonneg hC hpos]


theorem Deep.half (o : Orbit p) (ht : Tails p C) (h : Deep o D θ)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (e : Fin (4*o.N)) (out : Bool) :
    Half (period o (atNode o.w e out 0)) B.α θ (2*(C+1))
      (eps o.J) (B.tol o.J (e.val/4)) out (o.w (mark e out)) D (track o e out) := by
  have hC := ht.nonneg
  have aux (i : ℕ) (hi : i < o.w (mark e out)) (hd : D ≤ depth out (o.w (mark e out)) i) :
      ‖inc (track o e out) i‖ ≤ 2*(C+1)*(eps o.J + fade B.α D) := by
    rw [← lesser_depth hi] at hd
    exact ht.close o (s := atNode o.w e out i) (t := atNode o.w e out (i+1))
      (by simp) (le_min_iff.mp hd).1 (le_min_iff.mp hd).2
  refine ⟨B.hα,by positivity,(eps_pos _).le,(tol_pos B.ha₀ _ _).le,?_,?_,?_⟩
  · intro hn
    apply aux <;> cases out <;> simp only [start,depth,Bool.false_eq_true,ite_false,ite_true] <;>
      omega
  · intro hn
    apply aux <;> cases out <;> simp only [stop,depth,Bool.false_eq_true,ite_false,ite_true] <;>
      omega
  · intro i hi hd he
    have hi' := Nat.lt_of_succ_lt hi
    have hh := h.error o ht hθ hθ' (step_at hi') (step_at hi) (by simp) (by simp)
      (by rw [lesser_depth hi']; exact hd) (by rw [lesser_depth hi]; exact he)
    rw [lesser_depth hi', lesser_depth hi, period_at, gen_at] at hh
    exact hh

theorem half_length (o : Orbit p) (e : Fin (4*o.N)) (out : Bool)
    (hw : Waits B.a B.shift K o.J o.w) :
    B.H o.J (e.val/4) ≤ (o.w (mark e out) : ℝ) ∧
    (o.w (mark e out) : ℝ) ≤ (3+4*B.a) * B.H o.J (e.val/4) := by
  have hn : o.w (mark e out) ≤ Trial.length o.w e.val := by
    unfold mark Trial.length
    split <;> omega
  exact ⟨(H_mono B.ha B.hshift B.hratio o.J (mark_range e out).1).trans (hw.lower _),
    (Nat.cast_le.mpr hn).trans (hw.steps _)⟩

theorem waits (p : Pattern B K) :
    ∀ᶠ o in Orbit.large p, Waits B.a B.shift K o.J o.w := by
  filter_upwards [(Orbit.tendsto_J p).eventually
    (eventually_waits B.ha B.hshift B.hratio K)] with o ho
  exact ho _ o.hw


theorem cost_step (o : Orbit p) (h : Tails p C) (e : Fin (4*o.N)) (out : Bool)
    {i : ℕ} (hi : i < o.w (mark e out)) :
    activeCost o (atNode o.w e out i) (atNode o.w e out (i+1)) ≤
      ‖inc (track o e out) i‖ + 2*(C+1)*fade B.α (depth out (o.w (mark e out)) i) +
        B.tol o.J (e.val/4) := by
  rw [← lesser_depth hi]
  exact h.cost o (step_at hi).1 (by simp) (min_le_left _ _) (min_le_right _ _)

/-- Sum the exponential error from the cut in the chronological
orientation, including halves shorter than the chosen depth. -/
theorem sum_fade (α : ℝ) (out : Bool) (n D : ℕ) :
    (∑ i ∈ Ico (start out D) (stop out n D), fade α (depth out n i)) =
      ∑ i ∈ range (n-D), fade α (D+i) := by
  rw [sum_Ico_eq_sum_range,span]
  calc
    _ = ∑ i ∈ range (n-D), fade α (D + (if out then (n-D)-1-i else i)) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [depth_shift (D := D) (n := n) (t := i) (by omega) (by omega)]
    _ = _ := by
      cases out
      · rfl
      · exact sum_range_reflect (fun i => fade α (D+i)) (n-D)


end Kirchhoff.Gevrey.Stationary
