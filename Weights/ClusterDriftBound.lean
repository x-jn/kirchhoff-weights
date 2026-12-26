module

public import Weights.ClusterSpread
public import Weights.ClusterDrift

@[expose] public section

/-!
# Drift over a packet flight

All bounds in this file use initial data only. The leading term comes
from the ordinary passive modes. The contribution of every packet
correction is estimated by its initial size and the parameter diameter.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open scoped Classical
open Damping.Arcs (Control factor factor_nonneg)

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β H T t s : ℝ} {p : Packets σ r} {Z : ℝ → Packets σ r} {b : ι → ℝ}

def sigmaCost (A : Finset ι) (H T : ℝ) (p z : Packets σ r) (b : ι → ℝ) :=
  (∑ j ∈ Aᶜ, 2 * |(central p j).1| * (factor H T * ‖central z j‖)^2) +
  ∑ j, fluxCost H T (b j) |(central p j).1| ‖central z j‖ ‖oscillation z j‖

def activeCost (A : Finset ι) (H T : ℝ) (z : Packets σ r) :=
  ∑ j ∈ A, (factor H T * ‖central z j‖)^2

def heatCost (A : Finset ι) (H T : ℝ) (p z : Packets σ r) :=
  2 * ∑ j ∈ A, |(central p j).2| * (factor H T * ‖central z j‖)^2

private theorem flux_scalar {x : Pair} (a : ℝ) {Q : ℝ} (hx : ‖x‖ ≤ Q) :
    |2*x.1*(a*x.2)| ≤ 2 * |a| * Q^2 := by
  have h1 := (Damping.Arcs.le_amp_fst x.1 x.2).trans hx
  have h2 := (Damping.Arcs.le_amp_snd x.1 x.2).trans hx
  have h := mul_le_mul h1 h2 (abs_nonneg _) ((norm_nonneg _).trans hx)
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos zero_lt_two]
  exact le_trans (le_of_eq (show 2 * |x.1| * (|a| * |x.2|) =
    2 * |a| * (|x.1| * |x.2|) by ring))
    (by rw [sq]; exact mul_le_mul_of_nonneg_left h (by positivity))

theorem OnArc.externalFlux_bound (h : OnArc ν β p Z (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) (hp : dissipative ν p)
    (hσ : ∀ j, 0 ≤ (central p j).2)
    (hb : ∀ j, ∀ᵐ q ∂ν j, ‖p j q - central p j‖ ≤ b j)
    (ht : t ∈ Icc 0 T) (A : Finset ι) :
    |externalFlux ν A p (Z t)| ≤ sigmaCost A H T p (Z 0) b := by
  let a := fun j => 2 * (central (Z t) j).1 * ((central p j).1 * (central (Z t) j).2)
  have he : externalFlux ν A p (Z t) = (∑ j ∈ Aᶜ, a j) + ∑ j, (fluxAt ν p (Z t) j - a j) := by
    change (∑ j, fluxAt ν p (Z t) j) - ∑ j ∈ A, a j = _
    rw [sum_sub_distrib,← sum_add_sum_compl A a]
    ring
  rw [he,sigmaCost]
  refine (abs_add_le _ _).trans (add_le_add
    ((abs_sum_le_sum_abs ..).trans (sum_le_sum ?_))
    ((abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)))
  · intro j _
    exact flux_scalar _ (h.amplitude hc (q := centre σ r j) (hσ j) ht)
  exact fun j _ => h.flux_error hc (hp j) (hσ j) (hb j) ht

theorem OnArc.active_bounds (h : OnArc ν β p Z (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) (hσ : ∀ j, 0 ≤ (central p j).2)
    (ht : t ∈ Icc 0 T) (A : Finset ι) :
    |activeX A (central (Z t))| ≤ activeCost A H T (Z 0) ∧
    |activeRate A (central p) (central (Z t))| ≤ heatCost A H T p (Z 0) := by
  have hm (j : ι) : ‖central (Z t) j‖ ≤ factor H T * ‖central (Z 0) j‖ :=
    h.amplitude hc (q := centre σ r j) (hσ j) ht
  constructor
  · refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro j _
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Damping.Arcs.le_amp_fst _ _).trans (hm j)) 2
  rw [activeRate,heatCost,abs_mul,abs_of_pos zero_lt_two]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)) zero_le_two
  intro j _
  rw [abs_mul,abs_of_nonneg (sq_nonneg (central (Z t) j).2),← sq_abs]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) ((Damping.Arcs.le_amp_snd _ _).trans (hm j)) 2)
    (abs_nonneg _)

theorem OnArc.drift (h : OnArc ν β p Z (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) (hp : dissipative ν p)
    (hσ : ∀ j, 0 ≤ (central p j).2)
    (hb : ∀ j, ∀ᵐ q ∂ν j, ‖p j q - central p j‖ ≤ b j)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (A : Finset ι) :
    |(reading ν A β (Z t)).1 - (reading ν A β (Z s)).1| ≤
      sigmaCost A H T p (Z 0) b * |t-s| ∧
    |(reading ν A β (Z t)).2 - (reading ν A β (Z s)).2| ≤
      (sigmaCost A H T p (Z 0) b * activeCost A H T (Z 0) + heatCost A H T p (Z 0)) * |t-s| := by
  have hm := fun u (hu : u ∈ Icc 0 T) => h.externalFlux_bound hc hp hσ hb hu A
  constructor
  · exact Damping.Arcs.increment (f := fun u => (reading ν A β (Z u)).1) (convex_Icc _ _)
      (fun u hu => ⟨_, h.reading_fst_deriv hu A, hm u hu⟩) ht hs
  refine Damping.Arcs.increment (f := fun u => (reading ν A β (Z u)).2) (convex_Icc _ _) ?_ ht hs
  intro u hu
  refine ⟨_, h.reading_snd_deriv hu A, (abs_sub _ _).trans ?_⟩
  obtain ⟨hmass,hheat⟩ := h.active_bounds hc hσ hu A
  rw [abs_mul]
  exact add_le_add (mul_le_mul (hm u hu) hmass (abs_nonneg _)
    ((abs_nonneg _).trans (hm u hu))) hheat

end Kirchhoff.Weights.Cluster
