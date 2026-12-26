module

public import Weights.CutMovingEnds
public import Weights.InverseContinue

@[expose] public section

/-!
# Continuation of the selected cut with its prescribed endpoints

The outer parameters vary in the full section base. On the original
stiffness and energy slice the continued bounded orbit equals the given
cut family throughout a frequency neighborhood. Both identifications
use local uniqueness, first at the marks and then on the bilateral orbit.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference.MovingMarks

open Filter Set Modal Modal.Mark Cascade Cascade.MarkTemplates CutAssembly
open scoped ContDiff Topology BoundedContinuousFunction

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {r : Fin 4}
    (m : MovingMarks β E B V y T) (P : Family a f g β E y T r) {h : Rates r}

abbrev Base (r : Fin 4) := Cut.Base (Fin (modes r))

def left (h : Rates r) (p : Base r) : Chart r :=
  m.coord a r (pair r) P.v false h p

def right (h : Rates r) (p : Base r) : Chart r :=
  P.b.frame (m.coord a r (pair r) P.v true h p)

/-- The physical marks and times supplied by the same supported charts
on both incident edges, after the given signs and changes of clock. -/
def Identified (h : Rates r) (p : Base r) : Prop :=
  start (p,m.left P h p) = m.pointAt a r (pair r) P.v false h p ∧
  start (P.b.target (p,m.right P h p)) = m.pointAt a r (pair r) P.v true h p ∧
  P.b.time 0 (p,m.left P h p) = m.timeAt a r (pair r) false h p ∧
  P.b.time 2 (p,m.right P h p) = m.timeAt a r (pair r) true h p

theorem agree_fixed (hk : ∀ d, anchor a r (pair r) d h ∈ V) :
    ∀ᶠ H in 𝓝 h,
      m.left P h ((β,E),H) = Cut.markedLeft a r (pair r) y P.v H ∧
      m.right P h ((β,E),H) = P.b.markedRight a r (pair r) y P.v H := by
  filter_upwards [m.agree_end P.v (hk false),m.agree_end P.v (hk true)] with H he hf
  simp only [left, right, coord, he.1, hf.1, Cut.markedLeft, Cut.markedRight, and_self]

private theorem start_positive {ι : Type} [Fintype ι] [DecidableEq ι]
    {i : ι} {p : Params i} (hp : p ∈ admissible i) : 0 < (start p).2 i :=
  (lift_mem_section (show p.2 ∈ Modal.Mark.domain p.1.1.1 p.1.1.2 i from hp)).2.1

theorem smooth_fixed (hk : ∀ d, anchor a r (pair r) d h ∈ V) :
    ContDiffAt ℝ ∞ (m.left P h) ((β,E),h) ∧ ContDiffAt ℝ ∞ (m.right P h) ((β,E),h) :=
  ⟨(m.smooth_end P.v (hk false)).1,
    P.b.frame.contDiff.contDiffAt.comp _ (m.smooth_end P.v (hk true)).1⟩

private theorem target_right (h : Rates r) (p : Base r) :
    P.b.target (p,m.right P h p) = (p,m.coord a r (pair r) P.v true h p) := by
  simp only [Cut.target, right, ContinuousLinearEquiv.symm_apply_apply]

theorem fixed (hw : h ∈ P.W) (hk : ∀ d, anchor a r (pair r) d h ∈ V) :
    ∀ᶠ p in 𝓝 (Cut.params β E h), P.b.Fixed 0 p (m.left P h p) ∧
      P.b.Fixed 2 p (m.right P h p) ∧ m.Identified P h p := by
  have hc := P.continued h hw
  obtain ⟨hl,hu,hL,hR⟩ := P.marks h hw
  have hl' : 0 < (Cut.markedState a r (pair r) y P.v false h).2 (pair r false 0) := by
    rw [← hl]
    exact start_positive (P.b.left.valid hc.first.mem.1)
  have hu' : 0 < (Cut.markedState a r (pair r) y P.v true h).2 (pair r true 0) := by
    rw [← hu]
    exact start_positive (P.b.right.valid (a := P.b.target _) hc.last.mem.1)
  have hr : P.b.target (Cut.params β E h,P.b.markedRight a r (pair r) y P.v h)
      ∈ P.b.right.source := hc.last.mem.1
  have ht : P.b.right.time (P.b.target (Cut.params β E h,
      P.b.markedRight a r (pair r) y P.v h)) = Cut.markedTime a r (pair r) T true h := hR
  rw [Cut.target_markedRight (pair := pair r) P.b β E a r y P.v h] at hr ht
  have hleft := m.branch_return (j := pair r) (v := P.v) P.b.left (hk false) (P.signs false) hc.first.mem.1 hL
    (hc.first.mem.2.trans_eq hL) hl'
  have hright := m.branch_return (j := pair r) (v := P.v) P.b.right (hk true) (P.signs true) hr ht
    (hc.last.mem.2.trans_eq hR) hu'
  filter_upwards [hleft,hright] with p hlp hrp
  obtain ⟨hs,hp,hf,hz,hτ⟩ := hlp
  obtain ⟨hs',hp',hf',hz',hτ'⟩ := hrp
  have hid := m.target_right P h p
  rw [← hid] at hs' hp' hf' hz' hτ'
  refine ⟨⟨⟨hs,hp⟩,hf.symm⟩,⟨⟨hs',hp'⟩,?_⟩,hz,hz',hτ,hτ'⟩
  exact congrArg P.b.frame hf'.symm

/-- Continue on the full base and identify the original family as its
fixed stiffness and energy slice. -/
theorem continued (hw : h ∈ P.W) (hk : ∀ d, anchor a r (pair r) d h ∈ V) :
    ∃ (x : Base r → ℤ →ᵇ Chart r) (μ C K : ℝ),
      0 < μ ∧ 0 ≤ C ∧ 0 < K ∧ x ((β,E),h) = P.x h ∧ ContDiffAt ℝ ∞ x ((β,E),h) ∧
      (∀ᶠ H in 𝓝 h, x ((β,E),H) = P.x H) ∧
      ∀ᶠ p in 𝓝 (Cut.params β E h),
        P.b.Continued μ C K p (x p) (m.left P h p) (m.right P h p) ∧
        m.Identified P h p := by
  have hc := P.continued h hw
  obtain ⟨hl,hu⟩ := m.smooth_fixed P hk
  have hf := m.fixed P hw hk
  have hn := Inverse.nominal_of_continued hc P.rate
  obtain ⟨he,he'⟩ := (m.agree_fixed P hk).self_of_nhds
  rw [← he, ← he'] at hn
  obtain ⟨x,μ,C,K,hμ,hC,hK,hx,hx',hg,huniq⟩ := Inverse.continue_parameters
    (l := m.left P h) (u := m.right P h) hn hl.continuousAt hu.continuousAt
    (hf.mono fun _ hs => hs.1) (hf.mono fun _ hs => hs.2.1)
  refine ⟨x,μ,C,K,hμ,hC,hK,hx,hx',?_,(hg.and hf).mono fun _ hs => ⟨hs.1,hs.2.2.2⟩⟩
  have hW := P.isOpen.mem_nhds hw
  have ht : Tendsto (fun H => (((β,E),H),P.x H)) (𝓝 h) (𝓝 (((β,E),h),P.x h)) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds (P.continuous.continuousAt hW)
  filter_upwards [ht.eventually huniq,hW] with H hu' hm
  exact hu' (P.continued H hm).toOrbit

end Kirchhoff.Weights.CutReference.MovingMarks
