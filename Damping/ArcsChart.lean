module

public import Damping.ArcsInput
public import Damping.ArcsObserver

@[expose] public section

/-!
# Smooth chart families on a fixed energy slice

A family may be given pointwise by choosing finite trajectories and
their marked stops. Continuity of this choice is not an assumption.
The sign of the initial section and the orientation at arrival are
independent.
-/

noncomputable section

namespace Damping.Arcs

open Set Filter Kirchhoff
open scoped ContDiff Topology

variable {ι Z : Type*} [DecidableEq ι] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem smooth_orient [Fintype ι] (i : ι) (σ : ℝ) : ContDiff ℝ ∞ (orient i σ) := by
  unfold orient
  refine contDiff_fst.prodMk (contDiff_pi.mpr ?_)
  intro j
  by_cases hj : j = i <;> simp only [hj, ↓reduceIte] <;> fun_prop

theorem smooth_lift [Fintype ι] {i : ι} {β E X V : ℝ} (σ : ℝ)
    {χ : Z → Modal.Mark.Chart ι} {z : Z} (hχ : ContDiffAt ℝ ∞ χ z)
    (hm : 0 < Modal.Mark.margin β E (-X) (-V) i (χ z)) :
    ContDiffAt ℝ ∞ (fun q => sectionLift i σ β E X V (χ q)) z :=
  (smooth_orient i σ).contDiffAt.comp z (Modal.Mark.contDiffAt_restore
    contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const hχ hm)

theorem smooth_start [Fintype ι] {i : ι} {β E : ℝ} (σ : ℝ)
    {χ : Z → Modal.Mark.Chart ι} {z : Z} (hχ : ContDiffAt ℝ ∞ χ z)
    (hm : 0 < Modal.Mark.margin β E 0 0 i (χ z)) :
    ContDiffAt ℝ ∞ (fun q => start i σ β E (χ q)) z :=
  (smooth_orient i σ).contDiffAt.comp z (Modal.Mark.contDiffAt_restore
    contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const hχ hm)

structure StoppedAt (B A : Finset ι) (β H T r E E' σ τ u κ ν : ℝ)
    (W ρ d η : ι → ℝ) (P Q x v y w : ι → ℝ → ℝ)
    (i l : A) (a : Modal.Mark.Chart ↥A) (s S : ℝ) : Prop
    extends StartAt B A β H T r E E' σ W ρ d η P Q x v y w i a where
  hit : Hit T τ u κ ν (ρ l.val) (x l.val) (v l.val) s
  refHit : Hit T τ u κ ν (η l.val) (y l.val) (w l.val) S


variable {B A : Finset ι} {β H T r E E' σ m ε τ u κ ν : ℝ} {W L ρ d η : ι → ℝ}
  {P Q : ι → ℝ → ℝ} {i l : A}
  {χ : Z → Modal.Mark.Chart ↥A} {z : Z}
  {X V Y U : Z → ι → ℝ → ℝ} {D S : Z → ℝ}

theorem smooth_sample_union
    (ha : ContDiffAt ℝ ∞ (fun q => sample A (X q) (V q) 0) z)
    (hb : ∀ᶠ q in 𝓝 z, ∀ j ∈ B, X q j 0 = P j 0 ∧ V q j 0 = Q j 0) :
    ContDiffAt ℝ ∞ (fun q => sample (B ∪ A) (X q) (V q) 0) z := by
  have h (j : ↥(B ∪ A)) : ContDiffAt ℝ ∞ (fun q => X q j.val 0) z ∧
      ContDiffAt ℝ ∞ (fun q => V q j.val 0) z := by
    rcases Finset.mem_union.mp j.property with hj|hj
    · refine ⟨(contDiffAt_const (c := P j.val 0)).congr_of_eventuallyEq ?_,
        (contDiffAt_const (c := Q j.val 0)).congr_of_eventuallyEq ?_⟩
      · filter_upwards [hb] with q hq using (hq _ hj).1
      · filter_upwards [hb] with q hq using (hq _ hj).2
    · exact ⟨contDiffAt_pi.mp ha.fst ⟨_,hj⟩,contDiffAt_pi.mp ha.snd ⟨_,hj⟩⟩
  exact (contDiffAt_pi.mpr (fun j => (h j).1)).prodMk
    (contDiffAt_pi.mpr (fun j => (h j).2))

structure Family (B A : Finset ι) (β H T r E E' σ m ε τ u κ ν : ℝ)
    (W L ρ d η : ι → ℝ) (P Q : ι → ℝ → ℝ) (i l : A)
    (χ : Z → Modal.Mark.Chart ↥A) (z : Z)
    (X V Y U : Z → ι → ℝ → ℝ) (D S : Z → ℝ) : Prop where
  band : Band B A β H T r W L ρ d η
  slice : Slice B W β H T r E E' σ m ε P Q
  chart : ContDiffAt ℝ ∞ χ z
  nearby : ∀ᶠ q in 𝓝 z, m^2 ≤ Modal.Mark.margin β E 0 0 i (χ q) ∧
    StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q
      (X q) (V q) (Y q) (U q) i l (χ q) (D q) (S q)


theorem Family.actual (h : Family B A β H T r E E' σ m ε τ u κ ν W L ρ d η P Q
    i l χ z X V Y U D S) : LocalArc (B ∪ A) β H T r W ρ d l.val τ u κ ν X V D z := by
  refine ⟨Finset.subset_union_right l.property, ?_, ?_⟩
  · have hm := h.slice.positive h.band h.nearby.self_of_nhds.1
    apply smooth_sample_union (P := P) (Q := Q)
    · apply (smooth_lift σ h.chart hm).congr_of_eventuallyEq
      filter_upwards [h.nearby] with q hq using hq.2.lift
    · filter_upwards [h.nearby] with q hq using hq.2.fixed
  · filter_upwards [h.nearby] with q hq using ⟨hq.2.actual, hq.2.hit⟩

theorem Family.ideal (h : Family B A β H T r E E' σ m ε τ u κ ν W L ρ d η P Q
    i l χ z X V Y U D S) : LocalArc A β H T 0 0 η 0 l.val τ u κ ν Y U S z := by
  refine ⟨l.property, ?_, ?_⟩
  · have hm := (sq_pos_of_pos h.slice.margin).trans_le h.nearby.self_of_nhds.1
    apply (smooth_start σ h.chart hm).congr_of_eventuallyEq
    filter_upwards [h.nearby] with q hq using hq.2.model
  · filter_upwards [h.nearby] with q hq using ⟨hq.2.ideal, hq.2.refHit⟩

end Damping.Arcs
