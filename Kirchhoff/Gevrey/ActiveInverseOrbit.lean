module

public import Kirchhoff.Gevrey.ActiveInverseRows
public import Kirchhoff.Gevrey.MovingSpectrumCompare
public import Kirchhoff.Gevrey.Standard

@[expose] public section

/-!
# Projected rows of the actual orbits

At old labels the two lists of factors are compared before computing
the projected lines. No difference estimate for the projected lines at
recent labels is used.
-/

noncomputable section

namespace Kirchhoff.Gevrey.ActiveInverse

open Cascade Cascade.Trial Cascade.Trial.Active Cascade.MarkedFrames
open Aligned Filter
open scoped Classical

variable {B : Box} {K J R m W L N : ℕ} {w v : ℕ → ℕ} {p : Pattern B K}
    {η χ b M D E F C δ ν : ℝ} {o o' : Orbit p}

theorem projected_boundary (p : Pattern B K) (he : Frequencies.Admissible R p.freq)
    (χ b : ℝ) (time : Stops N v) (x : Table N v Gluing.Pair) :
    projected (v := v) p χ b (p.transfers he time x) = p.boundary he χ b time x := rfl
theorem line_close_of_defect (hη : 0 < η) (hb : 0 < b) (hb' : b ≤ 1)
    (hd : Clipping.DefectBounds K o.transfer o.divisors o.direction (η/16*b)) :
    Close p.route (o.line b) η := by
  have hχ : 0 < η/16 := by positivity
  have hc := Clipping.WithinClamp.of_defect hχ hb hb' (selected_unit p.route) hd
  intro s he i ha hp
  have h := Clipping.clampedBoundary_close hχ (selected_unit p.route s i)
    b K o.transfer o.divisors s i
  rw [Clipping.clampedBoundary, Clipping.clampedRow_eq hχ (hc s he i ha hp)] at h
  exact h.trans (by linarith)

theorem pull_line (P : Plan m W L o.N w o.w) (b : ℝ)
    {s : Node L w} {i : Mode L} (ho : Old m K i.val)
    (ha : i.val ∈ activeAt (edge s)) :
    pullLines P (o.line b) s i =
    Clipping.row b (fun j => o.transfer j (P.embedMode i))
      (o.divisors (P.embed s) (P.embedMode i))
      (outerStamp K s i) (stamp s) (selected p.route s i) := by
  rw [pullLines,Orbit.line,Clipping.boundary, Orbit.direction,
    P.old_outerStamp s i ho,P.past_stamp (old_active_edge ho ha),selected_embed]


theorem oldLines_of_ready
    (P : Plan m W L o.N w o.w) (Q : Plan m W L o'.N w o'.w)
    (hJ : 1 ≤ J) (hw : Scale.Waits B.a B.shift K J o.w)
    (hb : 0 < b) (hM : 0 ≤ M) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (c : Aligned.Spectrum p.route K)
    (hx : MovingSpectrum.Ready o c.δ M) (hy : MovingSpectrum.Ready o' c.δ M)
    (hm : Aligned.Matched K P Q o.transfer o'.transfer (E*D)) :
    OldLines P Q B K J (o.line b) (o'.line b) (rowCost B K b M c.C E) D := by
  intro s he i ho ha hn
  have hstep := MovingSpectrum.paired_of_matched (i := i) c hx hy (mul_nonneg hE hD)
    hm he ha hn ho
  have hlength := span_bound B p.pos hJ hw (s := P.embed s) (i := P.embedMode i)
    (P.endpoint_external he ha hn) ha (by rw [P.chart_embed]; exact hn)
  rw [P.old_outerStamp s i ho,P.past_stamp (old_active_edge ho ha),P.val_embedMode] at hlength
  rw [pull_line (o := o) P b ho ha,pull_line (o := o') Q b ho ha]
  exact (hstep.row_diff hb (selected_unit p.route s i)).trans
    (rowCost_bound B K hb hM (zero_le_one.trans c.one) hE hD i.val.1 hlength)

theorem StepDefect.mono {x : Table N w Gluing.Pair} {a c : ℝ}
    (h : StepDefect EdgeTypes.I (EdgeTypes.kind_card p.p p.tag) p.jac x a)
    (hle : a ≤ c) : StepDefect EdgeTypes.I (EdgeTypes.kind_card p.p p.tag) p.jac x c :=
  fun e i j hij => (h e i j hij).trans hle

theorem OldLines.mono {N' : ℕ} {v' : ℕ → ℕ}
    {P : Plan m W L N w v} {Q : Plan m W L N' w v'}
    {Φ : Boundary N v} {Ψ : Boundary N' v'} {a c : ℝ}
    (h : OldLines P Q B K J Φ Ψ a D)
    (hD : 0 ≤ D) (hle : a ≤ c) : OldLines P Q B K J Φ Ψ c D :=
  fun s hs i ho ha he => (h s hs i ho ha he).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Scale.H_nonneg ..)) hD)

#print axioms oldLines_of_ready

end Kirchhoff.Gevrey.ActiveInverse
