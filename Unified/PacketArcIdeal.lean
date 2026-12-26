module

public import Unified.PacketArcStop

@[expose] public section

/-!
# A stopped ideal active flight at a nearby frozen parameter

The nominal reference supplies the transverse gate and the uniform
frequency bounds. The perturbed initial state is solved on the whole
window before selecting a stopping time.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc

open Set Damping.Arcs
open Cascade.UniformInverse (Space)

variable {ι : Type*} [DecidableEq ι]

structure IdealStop (A : Finset ι) (H T τ u σ m β E θ : ℝ) (i l : A)
    (η : ι → ℝ) (z : Modal.Mark.Chart ↥A) where
  y : ι → ℝ → ℝ
  w : ι → ℝ → ℝ
  finish : ℝ
  card : A.card ≤ 3
  bounded : Bounded A β H T 0 0 η 0 y w
  initial : sample A y w 0 = start i θ β E z
  hit : Hit T τ u σ m (η l.val) (y l.val) (w l.val) finish

namespace IdealStop

variable {A : Finset ι} {H T τ u σ m β E θ β' E' δ ε : ℝ} {i l : A}
    {η : ι → ℝ} {z z' : Modal.Mark.Chart ↥A} {f g : ι → ℝ → ℝ}
    (h : IdealStop A H T τ u σ m β E θ i l η z)

def signal : StoppedSignal A (ceiling H) T τ u σ m l η 0 where
  x := h.y
  v := h.w
  c := stiffness A β h.y
  finish := h.finish
  active := h.bounded.ideal_active h.card
  hit := h.hit
  vanishes := fun _ _ _ => rfl

theorem offset (v : ℝ) : h.signal.offset v = β :=
  add_sub_cancel_right β (mass A h.y v)

theorem matrix (j : A) :
    h.signal.matrix j = Oop 0 (curve A β T h.y) (η j.val) h.finish := by
  rw [StoppedSignal.matrix,Pi.zero_apply,zero_div]
  rfl

theorem receives {J : Type*} [Fintype J] {α ω : J → A} {s : J → ℝ}
    {χ : Space J → Modal.Mark.Chart ↥A} {x : Space J}
    (hs : Slots i α ω χ s) (hz : z = χ x) : h.signal.receives α x := by
  intro j
  change readSlots α (sample A h.y h.w 0) j = _
  rw [h.initial,hz,readSlots,start_other _ _ _ _ (hs.other j),hs.pad]


theorem of_reference (r : Reference A β H T E θ δ τ u σ m η f g i l z)
    (hc : A.card ≤ 3) (hθ : |θ| = 1) (hβ : 0 < β') (hb : β' ≤ H)
    (hk : 1 ≤ H*β') (hE : E' ≤ H) (hm : 0 ≤ Modal.Mark.margin β' E' 0 0 i z')
    (hgap : |β'-β| ≤ ε)
    (hx : ‖start i θ β' E' z' - start i θ β E z‖ ≤ ε)
    (hsmall : activePair (ceiling H) T * ε < m*u)
    (hspeed : speedError (ceiling H) T * ε ≤ m) :
    Nonempty (IdealStop A H T τ u σ m β' E' θ i l η z') := by
  obtain ⟨y,w,hy,_,hw,_⟩ := support_sample (B := ∅) (A := A) (by simp)
    hβ η 0 (by simp) f g (start i θ β' E' z') T
  rw [Finset.empty_union] at hy
  have he : energy A β' y w 0 = E' := by
    rw [← sample_energy,hw]
    exact start_energy hθ hm
  have h₁ : ∀ j ∈ A, |η j| ≤ H := by
    simpa only [Pi.zero_apply,add_zero] using r.ideal.freq
  have h₂ : ∀ j ∈ A, η j^2 ≤ H := by
    simpa only [Pi.zero_apply,add_zero] using r.ideal.square
  have ha := ideal_bounded r.ideal.one r.ideal.time hβ hb hk h₁ h₂ hy (he.trans_le hE)
  have hi : ‖sample A y w 0 - sample A f g 0‖ ≤ ε := by rw [hw,r.initial]; exact hx
  have hA := ideal_aligned hgap ((abs_nonneg _).trans hgap) (sample_deviation hi) η T
  obtain ⟨t,ht,_⟩ := hA.hit (ha.ideal_active hc) (r.ideal.ideal_active hc)
    l.property r.gate r.zero r.speed r.width hsmall hspeed
  exact ⟨⟨y,w,t,hc,ha,hw,ht⟩⟩

end IdealStop
end Kirchhoff.Unified.Arc
