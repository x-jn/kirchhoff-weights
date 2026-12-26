module

public import Damping.SparsePast
public import Unified.InverseCoupled

@[expose] public section

/-!
# Recovering all past node equations from a solved finite system

The local indices of a past slot run backward. The slot contains every
node from zero through introduction, including its active endpoint.
The transfer products in the line and in the recurrence come from the
same fixed point.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Directions
open Kirchhoff.Cascade.UniformInverse (Layout)
open Kirchhoff.Cascade.Trial.Active (Periods)
open Kirchhoff.Cascade.MarkedFrames (Block)
open Kirchhoff.Weights.Phase Kirchhoff.Weights.Inverse
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Passive
open Set Real

variable {κ : Type} {L : κ → Type} {J N : ℕ}
    {m : Layout κ (Fin J)} {I : ∀ k, L k}
    {b : SwitchBox m I N} {left right : Periods L}
    {T : b.box → Bands m L} {X Y : b.box → m.States L}
    {F : b.box → Slot m I → ℕ → Op} {damp : b.box → Slot m I → ℕ → ℝ}
    {loss : b.box → ℕ → ℝ} {t : b.box}
    {g β R a A B c d μ : ℝ} {G S H : ℕ → ℝ} {p : ℕ → ℕ}
    {s W n : ℕ} {ω δ : Label → ℝ} {C : Join.Chain β ω δ n} {i : Label}

theorem chainIncoming_of_solution (h : b.Solves left right X Y T F damp loss t)
    (hl : ∀ k j, Block (left k j)) (hr : ∀ k j, Block (right k j))
    (z : Slot m I) (hz : z.future = false) (hN : z.inner ≤ N)
    (hend : z.inner < n)
    (hmatch : ∀ w : z.Local N,
      arcNode C i (z.index w) = asPair.symm (t.val.2.1 z w))
    (hp : Allowed S H W p) (hst : s ≤ z.inner)
    (hprod : z.product (T t) = travel (F t z) s z.inner)
    (hdamp : ∀ j < z.inner, damp t z j = exponent a R β g S H p C.D j)
    (ht : PastData (F t z) C.D G (z.vector left right) s z.inner A B c d μ (μ/4) (H (i.1-1)))
    (hexp : exp (2*μ*H (i.1-1)) ≤ divisor G 0 (z.inner-s)) :
    ChainIncoming C i g a R A B c d μ S H W := by
  refine ⟨p,F t z,G,z.vector left right,s,z.inner,hend,hst,z.vector_unit hl hr,
    hp,ht,hexp,?_,?_⟩
  · have hm := hmatch (z.bound N)
    rw [z.index_bound, ← h.2.2.2.1 z] at hm
    rw [hm, ← hprod]
    exact z.line_mem h.2.2.1
  intro j hj
  have hjs : j+1 ≤ z.inner := hj
  obtain ⟨w,hw⟩ := z.index_surjective (hj.le.trans hN) (by simpa [hz] using hj.le)
  obtain ⟨v,hv⟩ := z.index_surjective (hjs.trans hN) (by simpa [hz] using hjs)
  have h₁ := hmatch w
  have h₂ := hmatch v
  rw [hw] at h₁
  rw [hv] at h₂
  have hstep := h.2.2.2.2.2.1 z w v (by rw [hw,hv])
  rw [hw,physical,hdamp j hj] at hstep
  rw [h₁,h₂,hstep,ContinuousLinearEquiv.symm_apply_apply,physical]

end Damping.Sparse
