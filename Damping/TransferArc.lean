module

public import Damping.TransferFastArc
public import Damping.ArcsProfile
public import Weights.OldModel

@[expose] public section

/-!
# Instantiating the profile estimates on finite modal arcs

The extended stiffness is sampled only on the physical time interval.
Its first and second derivatives on that interval come from the modal
equations, including the one-sided derivatives at the endpoints.
-/

noncomputable section
namespace Damping.Transfer

open Kirchhoff Kirchhoff.Gevrey.Averaging
open Kirchhoff.Weights.Old (Period)
open Damping.Arcs
open Real Set

variable {ι : Type*} {I : Finset ι}
variable {β H M T t r k δ : ℝ} {W ρ d : ι → ℝ} {x v : ι → ℝ → ℝ}
variable {c b : ℝ → ℝ}

def physical (c : ℝ → ℝ) (T : ℝ) := Period.ofPhysical (Arcs.extend T c) T

theorem physical_valid (hc : Control M T c) (hT : Admissible M T) :
    Period.Valid M (physical c T) := by
  refine Period.Valid.of_physical hc.continuous_extend hT hc.one ?_
  intro t ht
  rw [extend_eq c ht]
  exact ⟨by rw [← one_div, div_le_iff₀' hc.pos]; exact hc.lower t ht, hc.upper t ht⟩

theorem physical_close {T' : ℝ} (hc : Control M T c) (hb : Control M T' b)
    (hT : |T-T'| ≤ δ) (he : ∀ t ∈ Icc 0 (min T T'), |c t-b t| ≤ δ) :
    Period.Close (physical c T) (physical b T') ((1+M)*δ) := by
  refine Period.Close.of_physical hc.time hb.time hc.pos.le ?_ ?_ hT ?_
  · intro t ht s hs
    rw [extend_eq c ht, extend_eq c hs]
    exact hc.increment ht hs
  · intro t ht s hs
    rw [extend_eq b ht, extend_eq b hs]
    exact hb.increment ht hs
  · intro t ht
    rw [extend_eq c ⟨ht.1, ht.2.trans (min_le_left _ _)⟩,
      extend_eq b ⟨ht.1, ht.2.trans (min_le_right _ _)⟩]
    exact he _ ht

def modalArc (I : Finset ι) (β T : ℝ) (ρ d : ι → ℝ) (x v : ι → ℝ → ℝ) : Arc :=
  { duration := T
    c := Arcs.extend T (stiffness I β x)
    g := flux I ρ x v
    h := curvature I β ρ d x v }

theorem modal_period (I : Finset ι) (β T : ℝ) (ρ d : ι → ℝ) (x v : ι → ℝ → ℝ) :
    (modalArc I β T ρ d x v).period = physical (stiffness I β x) T := rfl

theorem modal_period_valid (h : Bounded I β H T r W ρ d x v) (hM : Arcs.ceiling H ≤ M)
    (ht : Admissible M T) : Period.Valid M (modalArc I β T ρ d x v).period :=
  physical_valid (h.control.enlarge hM) ht

theorem modal_fast (h : Bounded I β H T r W ρ d x v) (hM : Arcs.ceiling H ≤ M)
    (h₂ : 2*(Arcs.ceiling H + 1)*Arcs.ceiling H ≤ M)
    (ht : T ≤ M) (hk : k^2 ≤ (2*M)⁻¹) :
    (modalArc I β T ρ d x v).Valid (2*M) k := by
  have hc := h.control.enlarge hM
  have hm := hc.one
  have hm' := hc.pos
  have h₁ : M ≤ 2*M := by linarith
  have hv (s : ℝ) (hs : s ∈ Icc 0 T) : M⁻¹ ≤ stiffness I β x s := by
    rw [← one_div, div_le_iff₀' hm']
    exact hc.lower _ hs
  refine ⟨h.time, ht.trans h₁, hc.continuous_extend, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    exact (h.sol.stiffness_hasDerivWithinAt (Finset.Subset.refl I) hu).congr_of_mem
      (fun _ hs => extend_eq (stiffness I β x) hs) hu
  · intro u hu
    exact h.sol.flux_hasDerivWithinAt hu
  · exact fun _ hu => (h.first hu).trans (hM.trans h₁)
  · exact fun _ hu => (h.second hu).trans (h₂.trans h₁)
  · intro u hu
    change (2*M)⁻¹ ^ 2 ≤ Arcs.extend T (stiffness I β x) u - k^2
    change u ∈ Icc 0 T at hu
    rw [extend_eq _ hu]
    have hl := inv_le_one_of_one_le₀ (by linarith : 1 ≤ 2*M)
    have hq := mul_le_of_le_one_right (by positivity : 0 ≤ (2*M)⁻¹) hl
    have he : (2*M)⁻¹ + (2*M)⁻¹ = M⁻¹ := by field_simp; ring
    rw [pow_two]
    linarith only [hq, he, hk, hv u hu]
  · intro u hu
    change Arcs.extend T (stiffness I β x) u - k^2 ≤ (2*M)^2
    change u ∈ Icc 0 T at hu
    rw [extend_eq _ hu]
    nlinarith only [hc.upper u hu, hm, sq_nonneg k]

end Damping.Transfer
