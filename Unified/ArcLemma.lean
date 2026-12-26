module

public import Unified.ArcData
public import Unified.ArcObserved
public import Damping.ArcsDouble
public import Damping.ArcsPadding

@[expose] public section

/-!
# The finite arcs lemma for the unified cascade

The hypotheses are the undamped reference data, the quantitative band
bounds and the neighborhood condition. The choice of constants in
theorem uniform precedes the choice of the finite supports.

* Uniform.step gives the actual stopped trajectory, the same-input
  comparison frozen at its own parameter and the bounds in Single.
* Uniform.passive_mark and Uniform.marked compare reduced columns
  with ideal marks and compare different marked parameters.
* Uniform.family and Uniform.differentiated compare derivatives in
  active coordinates at fixed passive pairs and total energy.
* Uniform.compare and Uniform.compare_union give the two-state
  estimates and loss comparison, including unequal stopping times.

The estimates hold on the entire common time interval. In particular
they apply up to the smaller of the two stopping times.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc

open Damping.Arcs
open Set Filter
open scoped ContDiff Topology

variable {ι : Type*} [DecidableEq ι] {A B B' I : Finset ι}
  {β E E' E'' H T m ν u a K C δ r σ τ κ t s t' s' D : ℝ}
  {W L ρ d η : ι → ℝ} {P Q P' Q' f g x v y w X V Y U : ι → ℝ → ℝ}
  {i l : A} {z z' b : Modal.Mark.Chart ↥A}


theorem Uniform.compare (h : Uniform β E H T m ν u a K C δ)
    (p : Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l z b)
    (p' : Input B A β E E'' H T m ν u a δ r σ τ κ W L ρ d η P' Q' f g i l z' b)
    (q : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l z t s)
    (q' : StoppedAt B A β H T r E E'' σ τ u κ ν W ρ d η P' Q' X V Y U i l z' t' s')
    (hD : 0 ≤ D) (hd : ∀ j, j ≠ i → ‖z j - z' j‖ ≤ D) :
    Twin (B ∪ A) B A β T r C (D + |E'-E''| + distance B L P Q P' Q') ρ d x v X V t t' :=
  h.bound.twin p.band q q' (p.slice h) (p'.slice h) (p.margin h) (p'.margin h) hD hd

theorem Input.pad (p : Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l z b)
    (h : Band I A β H T r W L ρ d η) (hp : Pad B I P Q) :
    Input I A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l z b :=
  ⟨h,p.near.pad hp,p.ref,p.sign,p.lower⟩


theorem Uniform.compare_union (h : Uniform β E H T m ν u a K C δ)
    (p : Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l z b)
    (p' : Input B' A β E E'' H T m ν u a δ r σ τ κ W L ρ d η P' Q' f g i l z' b)
    (q : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l z t s)
    (q' : StoppedAt B' A β H T r E E'' σ τ u κ ν W ρ d η P' Q' X V Y U i l z' t' s')
    (hI : Band I A β H T r W L ρ d η)
    (hp : Pad B I P Q) (hp' : Pad B' I P' Q')
    (hx : ∀ j ∉ B ∪ A, x j = 0 ∧ v j = 0)
    (hx' : ∀ j ∉ B' ∪ A, X j = 0 ∧ V j = 0)
    (hD : 0 ≤ D) (hd : ∀ j, j ≠ i → ‖z j - z' j‖ ≤ D) :
    Twin (I ∪ A) I A β T r C (D + |E'-E''| + distance I L P Q P' Q') ρ d x v X V t t' :=
  h.compare (p.pad hI hp) (p'.pad hI hp')
    (q.pad hI.window hp (pad_passive hp.subset hI.disjoint hx))
    (q'.pad hI.window hp' (pad_passive hp'.subset hI.disjoint hx')) hD hd


variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {χ : Z → Modal.Mark.Chart ↥A} {z₀ : Z}
  {X₁ V₁ Y₁ U₁ : Z → ι → ℝ → ℝ} {D₁ S₁ : Z → ℝ}

theorem Uniform.family (h : Uniform β E H T m ν u a K C δ)
    (p : Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l (χ z₀) b)
    (hχ : ContDiffAt ℝ ∞ χ z₀) :
    ∃ X₁ V₁ Y₁ U₁ D₁ S₁,
      Family B A β H T r E E' σ m (inputError B W P Q r E E') τ u κ ν W L ρ d η P Q
        i l χ z₀ X₁ V₁ Y₁ U₁ D₁ S₁ :=
  p.near.family p.band p.sign h.energy h.speed h.radius p.ref hχ

structure Differentiated (B A : Finset ι) (β T C ε : ℝ) (ρ d η : ι → ℝ)
    (X V Y U : Z → ι → ℝ → ℝ) (D S : Z → ℝ) (z₀ : Z) : Prop where
  time : ContDiffAt ℝ ∞ D z₀ ∧ ContDiffAt ℝ ∞ S z₀
  actual : ContDiffAt ℝ ∞ (fun q => sample A (X q) (V q) (D q)) z₀
  ideal : ContDiffAt ℝ ∞ (fun q => sample A (Y q) (U q) (S q)) z₀
  active : ‖fderiv ℝ (fun q => sample A (X q) (V q) (D q)) z₀ -
    fderiv ℝ (fun q => sample A (Y q) (U q) (S q)) z₀‖ ≤ C * ε

  external : ∀ j ∈ A, ∀ k : ℝ, d j = ρ j * k →
    ContDiffAt ℝ ∞ (fun q => Oop k (curve (B ∪ A) β T (X q)) (ρ j) (D q)) z₀ ∧
    ContDiffAt ℝ ∞ (fun q => Oop 0 (curve A β T (Y q)) (η j) (S q)) z₀ ∧
    ‖fderiv ℝ (fun q => Oop k (curve (B ∪ A) β T (X q)) (ρ j) (D q)) z₀ -
      fderiv ℝ (fun q => Oop 0 (curve A β T (Y q)) (η j) (S q)) z₀‖ ≤ C * ε

variable [CompleteSpace Z]

theorem Uniform.differentiated (h : Uniform β E H T m ν u a K C δ)
    (p : Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l (χ z₀) b)
    (q : Family B A β H T r E E' σ m (inputError B W P Q r E E') τ u κ ν W L ρ d η P Q
      i l χ z₀ X₁ V₁ Y₁ U₁ D₁ S₁)
    (hχ : ∀ᶠ z in 𝓝 z₀, ∀ j, j ≠ i → ‖χ z j - χ z₀ j‖ ≤ ‖z-z₀‖) :
    Differentiated B A β T C (inputError B W P Q r E E') ρ d η X₁ V₁ Y₁ U₁ D₁ S₁ z₀ := by
  have hs := p.near.mixed p.band h.radius
  have he := (p.near.input p.band.lower p.band.window.scale h.radius.one).1
  have hd := mul_le_mul_of_nonneg_right h.bound.differential he
  refine ⟨⟨q.actual.duration, q.ideal.duration⟩,
    q.actual.output Finset.subset_union_right, q.ideal.output (Finset.Subset.refl A),
    (q.derivative hs hχ).trans hd, ?_⟩

  intro j hj k hk
  have hk₀ := (p.band.window.damp _ (Finset.subset_union_right hj)).trans_eq hk
  have hz : 0 ≤ η j * 0 := by simp
  exact ⟨q.actual.transfer hk₀, q.ideal.transfer hz,
    (q.transfer_derivative hs hχ hj hk).trans hd⟩

theorem Uniform.derivative (h : Uniform β E H T m ν u a K C δ)
    (p : Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l z b) :
    ∃ X₁ V₁ Y₁ U₁ D₁ S₁,
      Family B A β H T r E E' σ m (inputError B W P Q r E E') τ u κ ν W L ρ d η P Q
        i l id z X₁ V₁ Y₁ U₁ D₁ S₁ ∧
      Differentiated B A β T C (inputError B W P Q r E E') ρ d η X₁ V₁ Y₁ U₁ D₁ S₁ z := by
  obtain ⟨X₁,V₁,Y₁,U₁,D₁,S₁,q⟩ := h.family (χ := id) (z₀ := z) p contDiffAt_id
  exact ⟨X₁,V₁,Y₁,U₁,D₁,S₁,q,
    h.differentiated p q (Eventually.of_forall fun z' j _ => norm_le_pi_norm (z'-z) j)⟩

end Kirchhoff.Unified.Arc
