module

public import Unified.ArcLemma
public import Kirchhoff.Cascade.ActiveSlots

@[expose] public section

/-!
# Stored active section coordinates

The omitted input and output labels may change. We pad only the
input and measure the output in its own slots. The input padding is
an isometry, and the output measurement a contraction. An external
column formula is asserted only for a slot retaining the same label.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc

open Damping.Arcs Filter
open Cascade.UniformInverse (Space)
open Cascade.ActiveSlots (pad pad_apply norm_pad)
open scoped ContDiff Topology

variable {ι J K : Type*} [Fintype J] [Fintype K]

def readLinear (θ : J → K) : Modal.State K →L[ℝ] Space J :=
  LinearMap.toContinuousLinearMap {
    toFun := readSlots θ
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

variable [DecidableEq ι] {B A : Finset ι}
  {β E E' H T m ν u a L₀ C δ r σ τ κ t s S : ℝ}
  {W L ρ d η : ι → ℝ} {P Q f g x v y w Y U : ι → ℝ → ℝ}
  {i l : A} {z : Space J} {b : Modal.Mark.Chart ↥A}

theorem Step.read {c : Modal.Mark.Chart ↥A}
    (q : Step B A β E E' H T r σ τ u κ ν C W ρ d η P Q x v y w Y U i l c t s S)
    (θ : J → A) :
    ‖readSlots θ (sample A x v t) - readSlots θ (sample A Y U S)‖ ≤ C * r := by
  rw [readSlots_sub]
  exact (readSlots_le θ _).trans q.output

theorem Step.columns (α : J ↪ A) (θ : J → A)
    (q : Step B A β E E' H T r σ τ u κ ν C W ρ d η P Q x v y w Y U i l (pad α z) t s S)
    (j : J) (hj : α j ≠ i) (hθ : θ j = α j)
    {k : ℝ} (hk : d (α j).val = ρ (α j).val * k) :
    readSlots θ (sample A x v t) j =
      Oop k (curve (B ∪ A) β T x) (ρ (α j).val) t (z j) ∧
    readSlots θ (sample A y w s) j =
      Oop 0 (curve A β T y) (η (α j).val) s (z j) ∧
    readSlots θ (sample A Y U S) j =
      Oop 0 (curve A (stiffness B β x 0) T Y) (η (α j).val) S (z j) := by
  have ha := (α j).property
  have hz : (0 : ι → ℝ) (α j).val = η (α j).val * 0 := by simp
  have hx := (q.stopped.other hj).1.trans (pad_apply α z _)
  have hy := (q.stopped.other hj).2.trans (pad_apply α z _)
  have h₀ := q.frozen.initial (α j).val ha
  have hY : (Y (α j).val 0,U (α j).val 0) = z j := (Prod.ext h₀.1 h₀.2).trans hx
  simp only [readSlots,hθ]
  exact ⟨(q.stopped.actual.original (Finset.subset_union_right ha) hk
      q.stopped.hit.mem).trans (congrArg _ hx),
    (q.stopped.ideal.original ha hz q.stopped.refHit.mem).trans (congrArg _ hy),
    (q.frozen.ideal.original ha hz q.frozen.refHit.mem).trans (congrArg _ hY)⟩

theorem Uniform.slots (h : Uniform β E H T m ν u a L₀ C δ)
    (α : J ↪ A) (θ : K → A)
    (p : Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l (pad α z) b)
    (q : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l (pad α z) t s) :
    ∃ X V Y U D S,
      Family B A β H T r E E' σ m (inputError B W P Q r E E') τ u κ ν W L ρ d η P Q
        i l (pad α) z X V Y U D S ∧
      Differentiated B A β T C (inputError B W P Q r E E') ρ d η X V Y U D S z ∧
      (t = D z ∧ s = S z ∧ Agree (B ∪ A) T x v (X z) (V z) ∧ Agree A T y w (Y z) (U z)) ∧
      ContDiffAt ℝ ∞ (fun q => readSlots θ (sample A (X q) (V q) (D q))) z ∧
      ContDiffAt ℝ ∞ (fun q => readSlots θ (sample A (Y q) (U q) (S q))) z ∧
      ‖fderiv ℝ (fun q => readSlots θ (sample A (X q) (V q) (D q))) z -
        fderiv ℝ (fun q => readSlots θ (sample A (Y q) (U q) (S q))) z‖ ≤
        C * inputError B W P Q r E E' := by
  obtain ⟨X,V,Y,U,D,S,hq⟩ := h.family (χ := pad α) (z₀ := z) p (pad α).contDiff.contDiffAt
  have hg : ∀ᶠ y in 𝓝 z, ∀ j, j ≠ i → ‖pad α y j - pad α z j‖ ≤ ‖y-z‖ := by
    refine Eventually.of_forall fun y j _ => ?_
    rw [← Pi.sub_apply,← map_sub]
    exact (norm_le_pi_norm _ j).trans_eq (norm_pad _ _)
  have hs := h.differentiated p hq hg
  have hr : ContDiff ℝ ∞ (readLinear θ) := (readLinear θ).contDiff
  have he := (p.near.input p.band.lower p.band.window.scale h.radius.one).1
  exact ⟨X,V,Y,U,D,S,hq,hs,q.unique hq.nearby.self_of_nhds.2,
    hr.contDiffAt.comp z hs.actual,hr.contDiffAt.comp z hs.ideal,
    (hq.read_derivative (p.near.mixed p.band h.radius) hg
      (readLinear θ) (readSlots_le θ)).trans
      (mul_le_mul_of_nonneg_right h.bound.differential he)⟩

end Kirchhoff.Unified.Arc
