module

public import Damping.ArcsChart
public import Damping.ArcsStop

@[expose] public section

/-!
# Derivative comparison for moving sections

The actual energy and all passive pairs are fixed. The smoothness
proof is qualitative. The norm of the derivative difference follows
from a quantitative finite difference estimate, so its constant does
not involve any finite-dimensional norm-equivalence factor.
-/

noncomputable section

namespace Damping.Arcs

open Set Filter Kirchhoff
open scoped ContDiff Topology

variable {ι : Type*} [DecidableEq ι]
  {B A : Finset ι} {β H T r E E' σ m ε τ u κ ν : ℝ} {W L ρ d η : ι → ℝ}
  {P Q x v y w x' v' y' w' : ι → ℝ → ℝ} {i l : A}
  {a b : Modal.Mark.Chart ↥A} {s t s' t' : ℝ}

theorem StoppedAt.arrivals
    (h : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l a s t)
    (h' : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x' v' y' w' i l b s' t') :
    Arrivals T τ u κ ν l (onSet A ρ) (onSet A η)
      (sample A x v) (sample A x' v') (sample A y w) (sample A y' w') s s' t t' :=
  ⟨h.hit, h'.hit, h.refHit, h'.refHit⟩

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {χ : Z → Modal.Mark.Chart ↥A} {z : Z}
  {X V Y U : Z → ι → ℝ → ℝ} {D S : Z → ℝ}

theorem Family.nonneg (h : Family B A β H T r E E' σ m ε τ u κ ν W L ρ d η P Q
    i l χ z X V Y U D S) : 0 ≤ sweepCost H T ν β E m * ε := by
  have p := h.band.window
  exact mul_nonneg (sweepCost_nonneg p.pos.le p.time h.nearby.self_of_nhds.2.hit.margin
    p.beta.le h.slice.reference h.slice.margin) (p.scale.trans (h.slice.bounds h.band).1)


theorem Family.mixed (h : Family B A β H T r E E' σ m ε τ u κ ν W L ρ d η P Q
    i l χ z X V Y U D S)
    (hsmall : sweepRadius H T ν β E m * ε ≤ ν/2)
    (hgap : ∀ᶠ q in 𝓝 z, ∀ j, j ≠ i → ‖χ q j - χ z j‖ ≤ ‖q-z‖) :
    ∀ᶠ q in 𝓝 z,
      ‖sample A (X q) (V q) (D q) - sample A (X z) (V z) (D z) -
        (sample A (Y q) (U q) (S q) - sample A (Y z) (U z) (S z))‖ ≤
          sweepCost H T ν β E m * ε * ‖q-z‖ ∧
      ∀ j ∈ A, ∀ k, d j = ρ j * k →
        ‖Oop k (curve (B ∪ A) β T (X q)) (ρ j) (D q) -
          Oop k (curve (B ∪ A) β T (X z)) (ρ j) (D z) -
          (Oop 0 (curve A β T (Y q)) (η j) (S q) -
            Oop 0 (curve A β T (Y z)) (η j) (S z))‖ ≤
          sweepCost H T ν β E m * ε * ‖q-z‖ := by
  obtain ⟨hm, hz⟩ := h.nearby.self_of_nhds
  filter_upwards [h.nearby, hgap] with q hq hd
  have p := hq.2.toStartAt.frame hz.toStartAt h.band
  have e := hq.2.toStartAt.signed hz.toStartAt h.band h.slice hq.1 hm (norm_nonneg _) hd
  have g := hq.2.arrivals hz
  exact ⟨e.stopped p g hsmall, fun _ hj _ hk => e.external p g hsmall hj hk⟩

variable [CompleteSpace Z]

theorem Family.derivative (h : Family B A β H T r E E' σ m ε τ u κ ν W L ρ d η P Q
    i l χ z X V Y U D S)
    (hsmall : sweepRadius H T ν β E m * ε ≤ ν/2)
    (hgap : ∀ᶠ q in 𝓝 z, ∀ j, j ≠ i → ‖χ q j - χ z j‖ ≤ ‖q-z‖) :
    ‖fderiv ℝ (fun q => sample A (X q) (V q) (D q)) z -
      fderiv ℝ (fun q => sample A (Y q) (U q) (S q)) z‖ ≤ sweepCost H T ν β E m * ε :=
  mixed_derivative (h.actual.output Finset.subset_union_right)
    (h.ideal.output (Finset.Subset.refl A)) h.nonneg
    ((h.mixed hsmall hgap).mono (fun _ hc => hc.1))


theorem Family.transfer_derivative (h : Family B A β H T r E E' σ m ε τ u κ ν W L ρ d η P Q
    i l χ z X V Y U D S)
    (hsmall : sweepRadius H T ν β E m * ε ≤ ν/2)
    (hgap : ∀ᶠ q in 𝓝 z, ∀ j, j ≠ i → ‖χ q j - χ z j‖ ≤ ‖q-z‖)
    {j : ι} (hj : j ∈ A) {k : ℝ} (hk : d j = ρ j * k) :
    ‖fderiv ℝ (fun q => Oop k (curve (B ∪ A) β T (X q)) (ρ j) (D q)) z -
      fderiv ℝ (fun q => Oop 0 (curve A β T (Y q)) (η j) (S q)) z‖ ≤
      sweepCost H T ν β E m * ε := by
  have hd : 0 ≤ ρ j * k := (h.band.window.damp _ (Finset.subset_union_right hj)).trans_eq hk
  have hz : 0 ≤ η j * 0 := by simp
  exact mixed_derivative (h.actual.transfer hd) (h.ideal.transfer hz) h.nonneg
    ((h.mixed hsmall hgap).mono (fun _ hc => hc.2 j hj k hk))


/-- Read any desired set of coordinates on the target section. -/
theorem Family.read_derivative {Y' : Type*} [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    (h : Family B A β H T r E E' σ m ε τ u κ ν W L ρ d η P Q i l χ z X V Y U D S)
    (hsmall : sweepRadius H T ν β E m * ε ≤ ν/2)
    (hgap : ∀ᶠ q in 𝓝 z, ∀ j, j ≠ i → ‖χ q j - χ z j‖ ≤ ‖q-z‖)
    (π : Modal.State ↥A →L[ℝ] Y') (hπ : ∀ Z, ‖π Z‖ ≤ ‖Z‖) :
    ‖fderiv ℝ (fun q => π (sample A (X q) (V q) (D q))) z -
      fderiv ℝ (fun q => π (sample A (Y q) (U q) (S q))) z‖ ≤ sweepCost H T ν β E m * ε := by
  have h₁ := h.actual.output (A := A) Finset.subset_union_right
  have h₂ := h.ideal.output (Finset.Subset.refl A)
  refine mixed_derivative (π.contDiff.contDiffAt.comp z h₁)
    (π.contDiff.contDiffAt.comp z h₂) h.nonneg ?_
  filter_upwards [h.mixed hsmall hgap] with q hq
  rw [← map_sub, ← map_sub, ← map_sub]
  exact (hπ _).trans hq.1

end Damping.Arcs
