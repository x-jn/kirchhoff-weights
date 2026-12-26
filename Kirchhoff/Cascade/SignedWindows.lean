module

public import Kirchhoff.Cascade.SignedCut
public import Kirchhoff.Cascade.CutWindows

@[expose] public section

/-!
# Uniform return windows under changes of signs

The missing velocity is positive on the section and its axis is fixed.
Consequently both the exact input reserve and the time intervals for all
three branches survive reflection with the original constants.
-/

noncomputable section

namespace Kirchhoff.Cascade.Cut

open Modal Modal.Mark ReturnResidual BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
  {e : ι → ℝ} {D m v ρ R : ℝ}

theorem signed_inputRad {z : Params r} (hz : z ∈ admissible r)
    (he : ∀ i, e i ^ 2 = 1) (hr : e r = 1) :
    inputRad (signedParams r e z) = inputRad z := by
  have hs (q : Params r) (hq : q ∈ admissible r) : (start q).2 r ^ 2 = inputRad q := by
    rw [start, lift_v]
    exact Real.sq_sqrt (inputRad_positive hq).le
  rw [← hs _ (signed_admissible hz he hr), ← hs z hz, start_signedParams hz he hr]
  simp only [reflectPairs, hr, one_mul]

theorem Guard.signed {a : Branch r k} {z : Params r} (h : Guard a z D m v ρ)
    (he : ∀ i, e i ^ 2 = 1) (hr : e r = 1) (hk : e k = 1) :
    Guard (a.signed he hr hk) (signedParams r e z) D m v ρ := by
  refine ⟨⟨(a.signed_mem he hr hk).mpr h.safe.source, ?_, ?_, ?_⟩, h.speed, ?_⟩
  · rw [signed_inputRad (a.valid h.safe.source) he hr]
    exact h.safe.margin
  · rw [a.signed_time]
    exact h.safe.window
  · rw [a.signed_time]
    exact h.safe.duration
  · rw [a.signed_time]
    exact h.duration

variable {b : Cut r k} {p : Base ι} {x : ℤ →ᵇ Coords r}

theorem Windows.signed (h : b.Windows p x D m v ρ R) (he : ∀ i, e i ^ 2 = 1)
    (hr : e r = 1) (hk : e k = 1) (hf : ∀ z, ‖b.frame z‖ = ‖z‖) :
    (b.signed he hr hk).Windows p (b.signedPath he hf x) D m v ρ R := by
  have near (n : ℤ) (d : Bool) (hd : atNode n = d) (q : Coords r)
      (hq : ‖q - b.signedPath he hf x n‖ ≤ R) :
      ‖b.coordSign e d q - x n‖ ≤ R := by
    rw [b.signedPath_apply, hd] at hq
    rwa [← b.norm_coordSign he hf d, map_sub, b.coordSign_twice he]
  refine ⟨?_, ?_, ?_⟩
  · intro n hn q hq
    have hq' := h.left n hn _ (near n false (by simp [atNode, hn.le]) q hq)
    rw [← b.coordSign_twice he false q]
    exact hq'.signed he hr hr
  · intro q hq
    have hq' := h.middle _ (near 0 false rfl q hq)
    rw [← b.coordSign_twice he false q]
    exact hq'.signed he hr hk
  · intro n hn q hq
    have hq' := h.right n hn _ (near n true (by simp [atNode, hn]) q hq)
    have hq'' := hq'.signed he hk hk
    rw [← b.target_pointSign] at hq''
    change Guard (b.right.signed he hk hk)
      (b.target (p,b.coordSign e true (b.coordSign e true q))) D m v ρ at hq''
    rw [b.coordSign_twice he] at hq''
    exact hq''

end Kirchhoff.Cascade.Cut
