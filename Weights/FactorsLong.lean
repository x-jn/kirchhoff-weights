module

public import Weights.FactorsExtension
public import Weights.FactorsHomogeneous

@[expose] public section

/-!
# A single continuation for every long stay

The chart is fixed before any period length or any factor array. It
covers a compact neighborhood in stiffness and energy and a compact
interval for the ratio and the F factors.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Slow Slow.Chain Slow.Chain.Pattern Cascade Certificate.Symbolic
open Cascade.Factors Cascade.MarkTemplates Filter Topology Modal Modal.Mark
open Set Metric Homogeneous

abbrev Physical := ℝ × ℝ

def anchor : Physical := (1/2000,1001/2000)

def longData (q : Physical) (v : ℝ) : Data₂ := (q, longRate 1 (18/5) v)

theorem continuous_longData : Continuous (fun w : Physical × ℝ => longData w.1 w.2) :=
  continuous_fst.prodMk ((continuous_longRate 1 (18/5)).comp continuous_snd)

variable {w : AllRows} {ε : ℝ} {D : Paired w ε} {M : Marks w ε D.endpoints}

/-- Compatibility with the original chart is asserted at the physical
parameter of the cut, for every allowed pair of dilation and ratio. -/
structure LongFamily (M : Marks w ε D.endpoints) (F : (M.B 0).Family)
    (Q : Set Physical) (X : Set ℝ) : Prop where
  physical : Q ∈ 𝓝 anchor
  factors : X ∈ 𝓝 (1:ℝ)
  compact : IsCompact Q
  compact_factors : IsCompact X
  positive : ∀ q ∈ Q, 0 < q.1 ∧ 0 < q.2
  pos : ∀ d ∈ X, 0 < d
  original : ∀ v ∈ X, ∀ d ∈ X, let h := d • longRate 1 (18/5) v
    (0,h) ∈ M.V ∧ state F (Nearby.settings h) = M.y (0,h) ∧
    period F (Nearby.settings h) = M.T (0,h)
  scale : ∀ q ∈ Q, ∀ v ∈ X, ∀ d ∈ X,
    let x := longData q v
    x ∈ F.base ∧ 0 < period F x ∧ dilate x d ∈ F.base ∧ period F x / d ∈ (M.B 0).window

theorem long_family (M : Marks w ε D.endpoints) :
    ∃ (F : (M.B 0).Family) (Q : Set Physical) (X : Set ℝ), LongFamily M F Q X := by
  obtain ⟨F,hF,hnear⟩ := first_family M
  let p : Physical × ℝ × ℝ := (anchor,1,1)
  let A (t : Physical × ℝ × ℝ) := longData t.1 t.2.1
  let H (t : Physical × ℝ × ℝ) := t.2.2 • longRate 1 (18/5) t.2.1
  have hA : Continuous A :=
    continuous_fst.prodMk ((continuous_longRate 1 (18/5)).comp continuous_snd.fst)
  have hH : Continuous H :=
    continuous_snd.snd.smul ((continuous_longRate 1 (18/5)).comp continuous_snd.fst)
  have hAp : A p = Nearby.settings (Pattern.freq ε 0) := by
    unfold A longData p
    simp only [first_rate ε]
    rfl
  have hHp : H p = Pattern.freq ε 0 := by
    unfold H p
    simp only [one_smul,first_rate ε]
  have hs := hH.tendsto p
  rw [hHp] at hs
  have hr := (hA.prodMk continuous_snd.snd).tendsto p
  rw [hAp] at hr
  have ht0 : 0 < period F (Nearby.settings (Pattern.freq ε 0)) := by
    have he := hnear.self_of_nhds
    rw [period, he.2.2.2]
    exact M.pos _ he.1
  have ht : ∀ᶠ t in 𝓝 p, 0 < period F (A t) := by
    have h := hA.tendsto p
    rw [hAp] at h
    exact ((F.contDiffAt_period hF).continuousAt.tendsto.comp h).eventually
      (Ioi_mem_nhds ht0)
  have hq : ∀ᶠ t in 𝓝 p, 0 < t.1.1 ∧ 0 < t.1.2 :=
    (continuous_fst.fst.continuousAt.eventually
      (Ioi_mem_nhds (show 0 < p.1.1 by norm_num [p,anchor]))).and
      (continuous_fst.snd.continuousAt.eventually
        (Ioi_mem_nhds (show 0 < p.1.2 by norm_num [p,anchor])))
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hs.eventually hnear).and ((hr.eventually (near F hF)).and (ht.and hq)))
  let Q := closedBall anchor δ
  let X := closedBall (1:ℝ) δ
  have hmem (q : Physical) (hq : q ∈ Q) (v : ℝ) (hv : v ∈ X) (d : ℝ) (hd : d ∈ X) :
      (q,v,d) ∈ closedBall p δ := by
    rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq]
    exact max_le hq (max_le hv hd)
  have h0 : anchor ∈ Q := mem_closedBall_self hδ.le
  have h1 : (1:ℝ) ∈ X := mem_closedBall_self hδ.le
  refine ⟨F,Q,X,closedBall_mem_nhds _ hδ,closedBall_mem_nhds _ hδ,
    isCompact_closedBall _ _,isCompact_closedBall _ _,?_,?_,?_,?_⟩
  · intro q h
    exact (hsub (hmem q h 1 h1 1 h1)).2.2.2
  · intro d hd
    exact (hsub (hmem anchor h0 1 h1 d hd)).2.1.2.1
  · intro v hv d hd
    have hm := (hsub (hmem anchor h0 v hv d hd)).1
    exact ⟨hm.1,hm.2.2⟩
  · intro q h v hv d hd
    have hm := (hsub (hmem q h v hv d hd)).2
    exact ⟨hm.1.1,hm.2.1,hm.1.2.2⟩

end Kirchhoff.Weights.Coupled
