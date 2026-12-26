module

public import Unified.InverseIdealRead
public import Weights.OldCutGuard
public import Damping.ArcsReference

@[expose] public section

/-!
# From a transverse cut to a physical gate

A positive velocity in the undamped coordinates gives a positive
crossing speed after multiplication by the actual ideal frequency.
All gates have a common half-width and a common reserve.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Ideal

open Modal Modal.Mark Cascade Cascade.Cut Cascade.ReturnResidual
open Weights.Old Damping.Arcs Set BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
    {L : Type} [DecidableEq L] {A : Finset L}
    {H D T δ m d ν ξ : ℝ} {η : L → ℝ} {y w : L → ℝ → ℝ}
    {e : ι ≃ ↥A} {u : Axis r ≃ Axis k} {b : Cut r k}
    {n : ℤ} {p : Base ι} {x : ℤ →ᵇ Coords r}

omit [DecidableEq L] [Fintype ι] [DecidableEq ι] in
theorem low_eq (e : ι ≃ ↥A) (r k : ι) (n : ℤ) : low e r k n = e (omitted r k n) := by
  by_cases hn : 0 < n
  · simp [low,omitted,hn,hn.not_ge]
  · simp [low,omitted,hn,le_of_not_gt hn]


theorem state_eq (b : Cut r k) (p : Base ι) (x : ℤ →ᵇ Coords r) (n : ℤ) :
    state b p n (x n) = cutState b p x n := by
  by_cases hn : 0 < n
  · simp [state,cutState,hn,hn.not_ge]
  · simp [state,cutState,hn,le_of_not_gt hn]

theorem margin_eq (e : ι ≃ ↥A) (p : Base ι) (x : ℤ →ᵇ Coords r) (n : ℤ)
    (hf : b.frame = CutFrame.transport u) :
    Modal.Mark.margin p.1.1 p.1.2 0 0 (low e r k n) (chart e u n (x n)) =
      if n ≤ 0 then rad p.1.1 p.1.2 r (x n)
      else rad p.1.1 p.1.2 k (b.frame.symm (x n)) := by
  by_cases hn : n ≤ 0
  · simp only [low,ite_eq_left hn,Trial.margin_equiv]
    simp [chart,hn,rad]
  · simp only [low,ite_eq_right hn,Trial.margin_equiv]
    simp [chart,hn,rad,hf]


theorem margin_guard (e : ι ≃ ↥A) (hf : b.frame = CutFrame.transport u)
    (h : b.Windows p x D δ δ δ δ) (hδ : 0 < δ) (n : ℤ) :
    2 * δ^2 ≤ Modal.Mark.margin p.1.1 p.1.2 0 0 (low e r k n) (chart e u n (x n)) := by
  rw [margin_eq e p x n hf]
  apply le_trans (show 2 * δ^2 ≤ (2*δ)^2 by nlinarith)
  rcases lt_trichotomy n 0 with hn|rfl|hn
  · rw [ite_eq_left hn.le]
    exact (h.left n hn (x n) (by simpa using hδ.le)).safe.margin
  · rw [ite_eq_left le_rfl]
    exact (h.middle (x 0) (by simpa using hδ.le)).safe.margin
  · rw [ite_eq_right hn.not_ge]
    exact (h.right n hn (x n) (by simpa using hδ.le)).safe.margin


structure Bounds (p : Base ι) (H ξ : ℝ) : Prop where
  large : 1 ≤ H
  beta : 0 < p.1.1
  upper : p.1.1 ≤ H
  lower : 1 ≤ H * p.1.1
  energy : p.1.2 ≤ H
  pos : 0 < ξ
  slow : ∀ j, ξ ≤ p.2 j
  fast : ∀ j, |p.2 j| ≤ H
  square : ∀ j, (p.2 j)^2 ≤ H

structure Aperture (D H T δ d ν ξ : ℝ) : Prop where
  time : D < T
  margin : 0 < δ
  width : 0 < d
  radius : d ≤ δ
  speed : 0 < ν
  scaled : 3 * ν ≤ ξ * δ
  small : ceiling H * activeSpeed (ceiling H) T * d ≤ ν


theorem reference (hf : b.frame = CutFrame.transport u) (he : ∀ j, η (e j).val = p.2 j)
    (h : b.Windows p x D δ δ δ δ) (hg : Bounds p H ξ)
    (hw : Aperture D H T δ d ν ξ) (n : ℤ) :
    ∃ y w, Reference A p.1.1 H T p.1.2 1 δ (cutTime b p x n) d 1 ν η y w
      (low e r k n) (low e r k (n+1)) (chart e u n (x n)) := by
  have hm := margin_guard e hf h hw.margin n
  have hc := transverse_cut h hw.margin n
  have g : Gate T (cutTime b p x n) d 1 ν :=
    ⟨abs_one,hw.speed,hw.width,by linarith only [hc.left,hw.radius,hw.margin],
      by linarith only [hc.right,hw.radius,hw.time]⟩
  have ht := Ioo_subset_Icc_self (g.inside g.center)
  obtain ⟨y,w,hy,_,hi,_⟩ := support_sample (B := ∅) (A := A) (by simp) hg.beta
    η 0 (by simp) 0 0
    (Damping.Arcs.start (low e r k n) 1 p.1.1 p.1.2 (chart e u n (x n))) T
  rw [Finset.empty_union] at hy

  have hη (l : L) (hl : l ∈ A) : |η l| ≤ H ∧ (η l)^2 ≤ H := by
    obtain ⟨j,hj⟩ := e.surjective ⟨l,hl⟩
    have h' : η l = p.2 j := by simpa only [hj] using he j
    rw [h']
    exact ⟨hg.fast j,hg.square j⟩
  have h₀ : Bounded A p.1.1 H T 0 0 η 0 y w := by
    refine ideal_bounded hg.large (ht.1.trans ht.2) hg.beta hg.upper hg.lower
      (fun l hl => (hη l hl).1) (fun l hl => (hη l hl).2) hy ?_
    rw [← sample_energy,hi]
    exact (start_energy abs_one ((by positivity : 0 ≤ 2*δ^2).trans hm)).trans_le hg.energy

  have hz : pull e y w (cutTime b p x n) = cutFlow b p x n (cutTime b p x n) := by
    rw [cutFlow,← state_eq]
    exact pull_flow h₀ he (pull_start hf hi) ht
  refine ⟨y,w,h₀,hi,hm,g,?_,?_,hw.small⟩
  · rw [low_eq]
    exact (congrArg (fun v : Modal.State ι => v.1 (omitted r k (n+1))) hz).trans hc.zero
  · rw [low_eq,one_mul,he]
    have hv := hc.speed _ ⟨sub_le_self _ hw.margin.le,le_add_of_nonneg_right hw.margin.le⟩
    refine hw.scaled.trans (mul_le_mul (hg.slow _) ?_ hw.margin.le (hg.pos.le.trans (hg.slow _)))
    exact hv.trans_eq (congrArg (fun v : Modal.State ι => v.2 (omitted r k (n+1))) hz.symm)

end Kirchhoff.Unified.Stage.Ideal
