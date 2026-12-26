module

public import Kirchhoff.Cascade.SignedSampling
public import Kirchhoff.Cascade.CutWindows

@[expose] public section

/-!
# Physical representatives along a continued cut

Deletion of the receiving oscillator changes at the flight. The next
section representative, including that deleted pair, is precisely
the state at the selected event. The claim applies to each frozen
physical parameter separately.
-/

noncomputable section
namespace Kirchhoff.Weights.Old

open Cascade Modal Modal.Mark Set BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
    {b : Cut r k} {p : Cut.Base ι} {x : ℤ →ᵇ Coords r} {n : ℤ}

def omitted (r k : ι) (n : ℤ) := if 0 < n then k else r

def cutState (b : Cut r k) (p : Cut.Base ι) (x : ℤ →ᵇ Coords r) (n : ℤ) :=
  if 0 < n then start (b.target (p,x n)) else start (p,x n)

def cutTime (b : Cut r k) (p : Cut.Base ι) (x : ℤ →ᵇ Coords r) (n : ℤ) :=
  b.time (Cut.tag n) (p,x n)

def cutFlow (b : Cut r k) (p : Cut.Base ι) (x : ℤ →ᵇ Coords r) (n : ℤ) :=
  flow p.1.1 p.2 (cutState b p x n)

theorem start_mem {w : Params r} (hw : w ∈ admissible r) :
    start w ∈ sectionSet w.1.1.1 w.1.1.2 r :=
  lift_mem_section (show w.2 ∈ domain w.1.1.1 w.1.1.2 r from hw)

theorem cut_section (h : b.Orbit p x) (n : ℤ) :
    cutState b p x n ∈ sectionSet p.1.1 p.1.2 (omitted r k n) := by
  have hm := h.mem n
  rcases lt_trichotomy n 0 with hn|rfl|hn
  · rw [Cut.tag_left hn] at hm
    rw [cutState,omitted,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact start_mem (b.left.valid hm.1)
  · exact start_mem (b.fly.valid hm.1)
  · rw [Cut.tag_right hn] at hm
    rw [cutState,omitted,ite_eq_left hn,ite_eq_left hn]
    exact start_mem (b.right.valid hm.1)

theorem cut_next (h : b.Orbit p x) (n : ℤ) :
    cutFlow b p x n (cutTime b p x n) = cutState b p x (n+1) := by
  have hm := h.mem n
  unfold cutFlow cutState cutTime
  rw [h.step n]
  rcases lt_trichotomy n 0 with hn|rfl|hn
  · rw [Cut.tag_left hn] at hm ⊢
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact (b.left.start_advance hm.1).symm
  · rw [Cut.tag_zero] at hm ⊢
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    change b.fly.hit (p,x 0) = start (p,b.frame.symm (b.frame (b.fly.map (p,x 0))))
    rw [b.frame.symm_apply_apply]
    exact (b.fly.start_advance hm.1).symm
  · rw [Cut.tag_right hn] at hm ⊢
    rw [ite_eq_left hn,ite_eq_left (by omega)]
    change b.right.hit (b.target (p,x n)) =
      start (p,b.frame.symm (b.frame (b.right.map (b.target (p,x n)))))
    rw [b.frame.symm_apply_apply]
    exact (b.right.start_advance hm.1).symm

theorem cut_signed (h : b.Orbit p x) {e : ι → ℝ} (he : ∀ i, e i ^ 2 = 1)
    (hr : e r = 1) (hk : e k = 1) (hf : ∀ z, ‖b.frame z‖ = ‖z‖) (n : ℤ) :
    cutState (b.signed he hr hk) p (b.signedPath he hf x) n =
      reflectPairs e (cutState b p x n) := by
  have hm := h.mem n
  rcases lt_trichotomy n 0 with hn|rfl|hn
  · rw [Cut.tag_left hn] at hm
    simp only [cutState,ite_eq_right (by omega : ¬0 < n)]
    have heq : (p,b.signedPath he hf x n) = signedParams r e (p,x n) := by
      rw [Cut.signedPath_apply,show Cut.atNode n = false by simp [Cut.atNode,not_lt.mpr hn.le]]
      rfl
    rw [heq]
    exact start_signedParams (b.left.valid hm.1) he hr
  · exact h.signed_initial he hr hf
  · rw [Cut.tag_right hn] at hm
    simp only [cutState,ite_eq_left hn]
    have heq : (p,b.signedPath he hf x n) = b.pointSign e true (p,x n) := by
      rw [Cut.signedPath_apply,show Cut.atNode n = true by simp [Cut.atNode,hn]]
      rfl
    rw [heq]
    change start (b.target (b.pointSign e true (p,x n))) = _
    rw [b.target_pointSign]
    exact start_signedParams (b.right.valid hm.1) he hk

end Kirchhoff.Weights.Old
