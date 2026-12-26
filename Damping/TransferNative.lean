module

public import Damping.TransferRoutes
public import Damping.TransferProducts
public import Weights.FactorsJoint

@[expose] public section

/-!
# The two physical long halves and every individual edge

All estimates use a single choice of the four boxes. The exact
joint factors are used on the undamped side, while the actual
frequencies of the trial may be rounded.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Damping.Waits
open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Coupled
open Kirchhoff.Weights.Old (EdgeBox)
open Kirchhoff.Weights.Phase (ProductBound)
open Kirchhoff.Unified.Stage (Schedule)

variable {ι : Type*} [DecidableEq ι] {Q : Set (ℝ × ℝ)}
variable {a f g β E δ : ℝ} {V : Set Key} {B : Fin 4 → MarkTemplates.Return}
    {y : Key → MarkTemplates.Pair} {D : Key → ℝ} {m : MovingMarks β E B V y D}
    {P : CutAssembly.System a f g β E y D} {Z : Four m P}
    {F : Trace ι} {X : Guide ι Q} {P₀ : Kirchhoff.Weights.Old.Reference Q}
    {z : ℕ → Profile.Quad} {S H U : ℕ → ℝ} {p : ℕ → ℕ} {n s t j l W : ℕ}
    {Y M C R T J η b L ε κ c B₀ ω α : ℝ} {d : Fin 4}

theorem Native.edge (h : Native F X Z S H p z δ n)
    (ht : Trial F X a R b L C T η J M ε κ U S H p n)
    (hc : Constants C T η J Y M) (hw : Schedule a R U S H)
    (hb : Budget a R α B₀ C T η J Y M (Real.exp (-δ)) κ U S H W)
    (hi : Label a R F.base B₀ c ω F.friction U l) (hδ : 0 < δ)
    (hz : ∀ d, EdgeBox Z d δ Y)
    (he : ∀ q : Q, ∀ j, markAt m P 0 (z j) false q = P₀.outOrbit j q ∧
      markAt m P 3 (z j) true q = P₀.inOrbit j q)
    (hρ : ω/freq R a j ≤ slowLimit M c) (hn : t ≤ n)
    (hl : middle S H p (4*j+d.val) ≤ s) (hu : t ≤ middle S H p (4*j+d.val+1)) :
    ProductBound (F.plane a R ω S H p n) s t (oldConst M (Real.exp (-δ)) B₀) := by
  refine ht.edge_products (f := flight S H p (4*j+d.val)) hc hw hb hi
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
    (h.long hz ht.step he) (h.regular (hz d) hc.valid hc.period j false)
    (h.regular (hz d) hc.valid hc.period j true) hρ hn ?_ ?_ ?_
  · intro u hs ht
    rw [nodeGen_of_edge _ _ _ (hl.trans hs) (ht.trans_le hu)]
    omega
  · intro u hs ht' hf
    exact h.left (hz d) (ht.step u (ht'.trans_le hn)) (ht'.trans_le hn) (hl.trans hs) hf
  · intro u _ ht' hf
    exact h.right (hz d) (ht.step u (ht'.trans_le hn)) (ht'.trans_le hn) hf (ht'.trans_le hu)

section Joint

open Kirchhoff.Slow Kirchhoff.Slow.Chain Kirchhoff.Slow.Chain.Pattern
open Kirchhoff.Certificate.Symbolic Kirchhoff.Cascade.Factors Filter
open Kirchhoff.Weights.Old (four_boxes)

variable {w₀ : AllRows} {ε₀ : ℝ} {D₀ : Paired w₀ ε₀} {M₀ : Marks w₀ ε₀ D₀.endpoints}
    {Y₀ : Set ℝ} {F₀ : (M₀.B 0).Family}
    {m₀ : MovingMarks (1/2000) (1001/2000) M₀.B M₀.V M₀.y M₀.T}
    {P₁ : CutAssembly.System (dilation ε₀) 1 (18/5) (1/2000) (1001/2000) M₀.y M₀.T}
    {Z₀ : Four m₀ P₁} {N : ℕ} [NeZero N] {d₀ : Param N} {D₁ : ℝ}

theorem Native.joint (h : Native F X Z₀ S H p (Profile.factors (Kirchhoff.Weights.Coupled.factors d₀)) δ n)
    (ht : Trial F X (dilation ε₀) R b L C T η J M ε κ U S H p n)
    (hz : ∀ d, EdgeBox Z₀ d δ Y)
    (hF : Matches M₀ F₀ m₀ Q Y₀) (hL : LongFamily M₀ F₀ Q Y₀)
    (hv : Real.exp (d₀ none) ∈ Y₀) (hj : ∀ j, χ d₀ j ∈ Y₀) :
    Long F X (reference F₀ Q (dilation ε₀) d₀) S H p Y (Real.exp (-δ)) n :=
  h.long hz ht.step (hF.both P₁ hL hv hj)

theorem eventual_native (hr : Room Z₀ δ D₁) (hL : LongFamily M₀ F₀ Q Y₀) :
    ∀ᶠ Y : ℝ in atTop, (∀ d, EdgeBox Z₀ d δ Y) ∧
      ∀ (N : ℕ) [NeZero N], ∀ z : Param N, Real.exp (z none) ∈ Y₀ →
        (∀ j, χ z j ∈ Y₀) → (reference F₀ Q (dilation ε₀) z).Regular Y :=
  (four_boxes hr).and (hL.regular (zero_lt_one.trans D₀.choices.grows))

end Joint
end Damping.Transfer.Modal
