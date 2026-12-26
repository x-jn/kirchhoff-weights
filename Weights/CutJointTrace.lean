module

public import Weights.CutMovingFamily
public import Weights.CutOpenModal
public import Weights.FactorsTrace

@[expose] public section

/-!
# Passive traces at moving supported marks

The two-mode formula is independent of both reflections and zero
extensions. Its value is the trace at the selected native mark at every
point of the chart, including when the scalar parameters vary.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference

open Filter Modal Modal.Mark Hyperbolic Cascade Cascade.MarkTemplates Cascade.Factors CutAssembly
open scoped Topology

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {r : Fin 4} {h : Rates r}

namespace MovingMarks

variable (m : MovingMarks β E B V y T)

def score (a : ℝ) (r : Fin 4) (h : Rates r) (d : Bool) (s : Base r × ℝ) : ℝ :=
  |tr (passiveTransfer s.1.1.1 (endpoint d (Cut.edge r (pair r) s.1.2))
    (m.state (anchor a r (pair r) d h) (normalized a r (pair r) d s.1))
    s.2 (m.timeAt a r (pair r) d h s.1))|

theorem score_native (P : Family a f g β E y T r) (h : Rates r) (d : Bool)
    (s : Base r × ℝ) :
    m.score a r h d s =
      |tr (passiveTransfer s.1.1.1 s.1.2
        (m.pointAt a r (pair r) P.v d h s.1) s.2 (m.timeAt a r (pair r) d h s.1))| := by
  rw [pointAt,passiveTransfer_lift (pair r d) (Cut.endpoint_edge r (pair r) s.1.2 d),
    passiveTransfer_reflect (P.signs d)]
  rfl

theorem score_base (ha : 0 < a) {d : Bool} (hk : anchor a r (pair r) d h ∈ V) (ρ : ℝ) :
    m.score a r h d (((β,E),h),ρ) =
      Coupled.markTrace a β y T d (Cut.edge r (pair r) h) ρ := by
  let k := anchor a r (pair r) d h
  have ht : 0 < m.period k ((β,E),k.2) :=
    (m.local_return k hk).self_of_nhds.2.2.positive
  have hp : 0 ≤ m.timeAt a r (pair r) d h ((β,E),h) :=
    (div_pos ht (pow_pos ha _)).le
  obtain ⟨_,he'⟩ := (m.agree_end (fun _ _ => 1) hk).self_of_nhds
  have hs : m.state k ((β,E),k.2) = y k := (m.agree _ hk).self_of_nhds.1
  change |tr (passiveTransfer β (endpoint d (Cut.edge r (pair r) h))
    (m.state k ((β,E),k.2)) ρ (m.timeAt a r (pair r) d h ((β,E),h)))| = _
  rw [passiveTransfer_trace _ _ _ _ hp, hs, he']
  rfl

theorem score_continuous {d : Bool} (hk : anchor a r (pair r) d h ∈ V) (ρ : ℝ) :
    ContinuousAt (m.score a r h d) (((β,E),h),ρ) := by
  let s : Base r × ℝ := (((β,E),h),ρ)
  let k := anchor a r (pair r) d h
  have hb : Tendsto (fun q : Base r × ℝ => q.1) (𝓝 s) (𝓝 ((β,E),h)) :=
    continuous_fst.tendsto _
  have ht := (m.smooth_end (fun _ _ => 1) hk).2.continuousAt.tendsto.comp hb
  have hn := ((smooth_normalized a r (pair r) d).continuous.tendsto ((β,E),h)).comp hb
  have hy := (m.local_return _ hk).self_of_nhds.1.continuousAt.tendsto.comp hn
  have hh := (((continuous_endpoint d).comp (Cut.continuous_edge r (pair r))).tendsto h).comp
    hb.snd_nhds
  have hr : Tendsto (fun q : Base r × ℝ => q.2) (𝓝 s) (𝓝 ρ) := continuous_snd.tendsto _
  have hm := CutOpen.transfer_limit hb.fst_nhds.fst_nhds hh hy hr ht
  have hc : Continuous (fun L : CutOpen.Op => tr L) :=
    (continuous_id.clm_apply (continuous_const (y := e₁))).fst.add
      (continuous_id.clm_apply (continuous_const (y := e₂))).snd
  exact ((hc.tendsto _).comp hm).abs

end MovingMarks
end Kirchhoff.Weights.CutReference
