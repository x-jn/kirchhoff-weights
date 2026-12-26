module

public import Damping.Arcs

@[expose] public section

/-!
# Changes of the active parameters on a single arc

Both the frequency and damping of a label are fixed on one edge. Passive
labels and active labels are arbitrary subsets of a common finite support.
-/

noncomputable section

namespace Damping.Arcs

open Set

variable {ι : Type*}

def flux (S : Finset ι) (ρ : ι → ℝ) (x v : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ S, 2 * x i t * (ρ i * v i t)

def curvature (I : Finset ι) (β : ℝ) (ρ d : ι → ℝ)
    (x v : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ I, (2 * (ρ i)^2 * (v i t ^ 2 - stiffness I β x t * x i t ^ 2)
    - 4 * ρ i * d i * x i t * v i t)

/-- The second coordinate of the moving parameter in (qd). -/
def activeEnergy (I B : Finset ι) (β : ℝ) (x v : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  energy I β x v t - mass B v t - potential β (mass B x t)

variable {I S B A : Finset ι} {β : ℝ} {ρ d : ι → ℝ} {x v : ι → ℝ → ℝ}
  {J : Set ℝ} {a b t : ℝ}

theorem IsArc.massX_hasDerivWithinAt (h : IsArc I β ρ d x v J)
    (hS : S ⊆ I) (ht : t ∈ J) :
    HasDerivWithinAt (mass S x) (flux S ρ x v t) J t :=
  mass_hasDerivWithinAt (w := fun i => ρ i * v i t) (fun i hi => (h t ht i (hS hi)).1)

theorem IsArc.massV_hasDerivWithinAt (h : IsArc I β ρ d x v J)
    (hS : S ⊆ I) (ht : t ∈ J) :
    HasDerivWithinAt (mass S v)
      (-stiffness I β x t * flux S ρ x v t - rate S d v t) J t := by
  have hd := mass_hasDerivWithinAt (I := S) (z := v)
    (w := fun i => -ρ i * stiffness I β x t * x i t - 2 * d i * v i t)
    (fun i hi => (h t ht i (hS hi)).2)
  have eq :
      -stiffness I β x t * flux S ρ x v t - rate S d v t =
        ∑ i ∈ S, 2 * v i t * (-ρ i * stiffness I β x t * x i t - 2 * d i * v i t) := by
    unfold flux rate
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [eq]
  exact hd

theorem IsArc.stiffness_hasDerivWithinAt (h : IsArc I β ρ d x v J)
    (hS : S ⊆ I) (ht : t ∈ J) :
    HasDerivWithinAt (stiffness S β x) (flux S ρ x v t) J t := by
  have hd := (hasDerivWithinAt_const t J β).add (h.massX_hasDerivWithinAt hS ht)
  rw [zero_add] at hd
  exact hd

theorem IsArc.flux_hasDerivWithinAt (h : IsArc I β ρ d x v J) (ht : t ∈ J) :
    HasDerivWithinAt (flux I ρ x v) (curvature I β ρ d x v t) J t := by
  unfold flux curvature
  refine HasDerivWithinAt.fun_sum (A := fun i u => 2 * x i u * (ρ i * v i u)) ?_
  intro i hi
  obtain ⟨hx,hv⟩ := h t ht i hi
  convert (hx.const_mul 2).mul (hv.const_mul (ρ i)) using 1
  ring

/-- Change of the scalar oscillator energy in the original damped variables. -/
theorem IsArc.pairEnergy_hasDerivWithinAt (h : IsArc I β ρ d x v J)
    (ht : t ∈ J) {i : ι} (hi : i ∈ I) :
    HasDerivWithinAt (fun u => stiffness I β x u * x i u ^ 2 + v i u ^ 2)
      (flux I ρ x v t * x i t ^ 2 - 4 * d i * v i t ^ 2) J t := by
  have hc := h.stiffness_hasDerivWithinAt (Finset.Subset.refl I) ht
  obtain ⟨hx,hv⟩ := h t ht i hi
  convert (hc.mul (hx.fun_pow 2)).add (hv.fun_pow 2) using 1
  norm_num
  ring

/-- A derivative identity that only uses the passive data and total energy. -/
theorem IsArc.activeEnergy_hasDerivWithinAt (h : IsArc I β ρ d x v J)
    (hB : B ⊆ I) (ht : t ∈ J) :
    HasDerivWithinAt (activeEnergy I B β x v)
      ((mass I x t - mass B x t) * flux B ρ x v t - (rate I d v t - rate B d v t)) J t := by
  have hq := ((h.energy_hasDerivWithinAt ht).sub
    (h.massV_hasDerivWithinAt hB ht)).sub
    (potential_hasDerivWithinAt β (h.massX_hasDerivWithinAt hB ht))
  convert hq using 1
  · rfl
  unfold stiffness
  ring

section Partition

variable [DecidableEq ι]

theorem mass_union (hBA : Disjoint B A) (z : ι → ℝ → ℝ) (t : ℝ) :
    mass (B ∪ A) z t = mass B z t + mass A z t :=
  Finset.sum_union hBA

theorem rate_union (hBA : Disjoint B A) (d : ι → ℝ) (v : ι → ℝ → ℝ) (t : ℝ) :
    rate (B ∪ A) d v t = rate B d v t + rate A d v t := by
  unfold rate
  rw [Finset.sum_union hBA, mul_add]

/-- The energy of the active coordinates uses the shifted stiffness. -/
theorem activeEnergy_eq (hBA : Disjoint B A) (β : ℝ) (x v : ι → ℝ → ℝ) (t : ℝ) :
    activeEnergy (B ∪ A) B β x v t = energy A (stiffness B β x t) x v t := by
  unfold activeEnergy energy stiffness
  rw [mass_union hBA, mass_union hBA, potential_add]
  ring

theorem IsArc.activeEnergy_derivative (h : IsArc (B ∪ A) β ρ d x v J)
    (hBA : Disjoint B A) (ht : t ∈ J) :
    HasDerivWithinAt (activeEnergy (B ∪ A) B β x v)
      (mass A x t * flux B ρ x v t - rate A d v t) J t := by
  have hq := h.activeEnergy_hasDerivWithinAt (Finset.subset_union_left (s₁ := B) (s₂ := A)) ht
  rw [mass_union hBA, rate_union hBA, add_sub_cancel_left, add_sub_cancel_left] at hq
  exact hq

end Partition

end Damping.Arcs
