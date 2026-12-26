module

public import Weights.CutJointGap
public import Kirchhoff.Slow.EndpointBlock

@[expose] public section

/-!
# Internal and external return blocks in the moving charts

The table uses the two-mode chart at the same anchor as the bilateral
connection. The proof treats every active pair, including the retained
high mode. Both the scalar energy parameters and all frequencies vary.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference.MovingMarks

open Filter Modal Modal.Mark Hyperbolic Cascade Cascade.MarkTemplates CutAssembly
open scoped Topology BoundedContinuousFunction

variable {a β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {r : Fin 4} {h : Rates r} {d : Bool}
    (m : MovingMarks β E B V y T)

def support (a : ℝ) (r : Fin 4) (h : Rates r) (d : Bool) (p : Base r) : Point :=
  let v := normalized a r (pair r) d p
  (v,read 0 (m.state (anchor a r (pair r) d h) v))

def table (a : ℝ) (r : Fin 4) (h : Rates r) (d : Bool) (p : Base r) :=
  (B (phase d r)).modalBlock (pair r d) (m.support a r h d p) p.2
    (a ^ offset d r) Trial.planarInternal

theorem support_base (hk : anchor a r (pair r) d h ∈ V) :
    m.support a r h d ((β,E),h) = Cut.supportPoint β E a r (pair r) y d h := by
  have he := (m.agree _ hk).self_of_nhds.1
  change (_,read 0 (m.state _ ((β,E),(anchor a r (pair r) d h).2))) = _
  rw [he]
  rfl

theorem table_base (hk : anchor a r (pair r) d h ∈ V) :
    m.table a r h d ((β,E),h) = Cut.endpointTable β E a r (pair r) B y d h := by
  rw [table,m.support_base hk]
  rfl

theorem support_continuous (hk : anchor a r (pair r) d h ∈ V) :
    ContinuousAt (m.support a r h d) ((β,E),h) := by
  have hc := (smooth_normalized a r (pair r) d).continuous.continuousAt (x := ((β,E),h))
  have hs := (m.local_return _ hk).self_of_nhds.1.continuousAt.comp_of_eq hc rfl
  exact hc.prodMk ((contDiff_read 0 1).continuous.continuousAt.comp hs)

theorem table_continuous (hk : anchor a r (pair r) d h ∈ V)
    (i : Cut.S (pair r d 0)) :
    ContinuousAt (fun p => m.table a r h d p i) ((β,E),h) := by
  let b := B (phase d r)
  have hp := m.support_continuous hk
  have hq : m.support a r h d ((β,E),h) ∈ b.source :=
    (m.local_return _ hk).self_of_nhds.2.2.source
  by_cases hi : i = unmarkedEmbedding (pair r d) 0 Trial.planarInternal
  · subst i
    simp only [table,Branch.modalBlock_internal]
    exact (b.continuousAt_internalBlock hq Trial.planarInternal).comp_of_eq hp rfl
  · simp only [table,Branch.modalBlock,ite_eq_right hi]
    have hs := (contDiffAt_start (b.valid hq)).continuousAt.comp_of_eq hp rfl
    have ht := (b.contDiffAt_time hq).continuousAt.comp_of_eq hp rfl
    have hr : ContinuousAt (fun p : Base r => p.2 i.val / a ^ offset d r) ((β,E),h) :=
      ((continuous_apply i.val).comp continuous_snd).continuousAt.div_const _
    exact CutOpen.transfer_limit hp.fst.fst.fst.tendsto hp.fst.snd.tendsto
      hs.tendsto hr.tendsto ht.tendsto

theorem table_near (hk : anchor a r (pair r) d h ∈ V)
    (hh : ∀ i, (anchor a r (pair r) d h).2 i ≠ 0)
    (hB : ∀ i, MarkedFrames.Block (Cut.endpointTable β E a r (pair r) B y d h i)) :
    ∀ᶠ s : Base r × ℝ in 𝓝 (((β,E),h),0), ∀ i,
      Area (m.table a r h d s.1 i) ∧ margin s.2 < |tr (m.table a r h d s.1 i)| := by
  let s : Base r × ℝ := (((β,E),h),0)
  let b := B (phase d r)
  have hp : ContinuousAt (fun u : Base r × ℝ => m.support a r h d u.1) s :=
    (m.support_continuous hk).comp_of_eq continuousAt_fst rfl
  have hsrc : m.support a r h d s.1 ∈ b.source :=
    (m.local_return _ hk).self_of_nhds.2.2.source
  have hn : ∀ᶠ u in 𝓝 s, ∀ i, (m.support a r h d u.1).1.2 i ≠ 0 :=
    eventually_all.mpr fun i =>
      ((continuous_apply i).continuousAt.comp hp.fst.snd).eventually_ne (hh i)
  have hl : Tendsto (fun u : Base r × ℝ => margin u.2) (𝓝 s) (𝓝 2) := by
    have hc : Continuous margin := by unfold margin; fun_prop
    simpa only [Function.comp_def,s,margin_zero] using (hc.comp continuous_snd).tendsto s
  have ht : ∀ᶠ u in 𝓝 s, ∀ i, margin u.2 < |tr (m.table a r h d u.1 i)| := by
    refine eventually_all.mpr fun i => ?_
    have hi : ContinuousAt (fun u : Base r × ℝ => m.table a r h d u.1 i) s :=
      (m.table_continuous hk i).comp_of_eq continuousAt_fst rfl
    have hx := hi.clm_apply (continuousAt_const (y := e₁))
    have hv := hi.clm_apply (continuousAt_const (y := e₂))
    have ht₀ : 2 < |tr (m.table a r h d s.1 i)| := by
      rw [show s.1 = ((β,E),h) from rfl,m.table_base hk]
      exact (hB i).2
    exact hl.eventually_lt (hx.fst.add hv.snd).abs.tendsto ht₀
  filter_upwards [hp.eventually (b.isOpen_source.mem_nhds hsrc),hn,ht] with u hu hn' ht' i
  exact ⟨b.modalBlock_area (pair r d) hu hn' u.1.2 (a ^ offset d r)
    Trial.planarInternal CutFrame.planar_unique i,ht' i⟩

variable {m} {f g : ℝ} {P : Family a f g β E y T r} {p : Base r}
    {μ C K : ℝ} {x : ℤ →ᵇ Chart r}

set_option maxHeartbeats 500000 in
/-- Both signed native section maps have the displayed diagonal table
as their full derivative, with the target in the prescribed ordering. -/
theorem table_derivatives (ha : 0 < a) (hf : P.b.frame = CutFrame.frame r)
    (hc : P.b.Continued μ C K p x (m.left P h p) (m.right P h p))
    (he : m.Identified P h p)
    (hm : ∀ d, let k := anchor a r (pair r) d h
      let v := normalized a r (pair r) d p
      MarkAt (B k.1) v (m.state k v) (m.period k v)) :
    ∀ (w : Chart r) (i : Cut.S (pair r false 0)),
      fderiv ℝ (fun z => P.b.map 0 (p,z)) (m.left P h p) w i =
        m.table a r h false p i (w i) ∧
      fderiv ℝ (fun z => P.b.map 2 (p,z)) (m.right P h p) w i =
        m.table a r h true p (CutFrame.axis r i) (w i) := by
  let Y (d : Bool) (_ : Key) := m.state (anchor a r (pair r) d h) (normalized a r (pair r) d p)
  let U (d : Bool) (_ : Key) := m.period (anchor a r (pair r) d h) (normalized a r (pair r) d p)
  intro w i
  constructor
  · exact Cut.left_endpoint_blocks (a := a) (r := r) (pair := pair r) (B := B)
      (β := p.1.1) (E := p.1.2) (y := Y false) (T := U false) (v := P.v) (h := p.2)
      P.b ha (hm false).source (hm false).time (P.signs false 1)
      hc.first he.2.2.1 w i
  · exact Cut.right_endpoint_blocks (a := a) (r := r) (pair := pair r) (B := B)
      (β := p.1.1) (E := p.1.2) (y := Y true) (T := U true) (v := P.v) (h := p.2)
      P.b ha (hm true).source (hm true).time (P.signs true 1)
      hc.last he.2.2.2 (CutFrame.axis r) hf w i

end Kirchhoff.Weights.CutReference.MovingMarks
