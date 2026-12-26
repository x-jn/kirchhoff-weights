module

public import Damping.ArcsBounds
public import Damping.ArcsLink

@[expose] public section

/-!
# Simultaneous comparison of two actual inputs

The section distance includes a chart displacement, a total energy
difference and a weighted difference of passive pairs. The two
support sets can first be enlarged by zero initial pairs.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff
open Kirchhoff.Cascade.ShortArcs (state_le)

variable {ι : Type*}

def curveGap (I : Finset ι) (β T : ℝ) (x X : ι → ℝ → ℝ) :=
  ⨆ z : Icc (0:ℝ) T, |stiffness I β x z.val - stiffness I β X z.val|

structure Twin (I B A : Finset ι) (β T r C Δ : ℝ) (ρ d : ι → ℝ)
    (x v X V : ι → ℝ → ℝ) (t t' : ℝ) : Prop where
  active : ∀ j ∈ A, ∀ k : ℝ, |k| ≤ 1 → d j = ρ j * k →
    ‖parameter I B β x v 0 - parameter I B β X V 0‖ +
      curveGap I β T x X + |t-t'| +
      ‖sample A x v t - sample A X V t'‖ +
      ‖Oop k (curve I β T x) (ρ j) t - Oop k (curve I β T X) (ρ j) t'‖ ≤ C * Δ
  passive : ∀ k : ℝ, |k| ≤ 1 → 2*k^2 ≤ β → ∀ R : ℝ,
    ‖Rop k (curve I β T x) R t - Rop k (curve I β T X) R t'‖ ≤ C * |R| * Δ
  loss : |Arcs.loss I d v 0 t - Arcs.loss I d V 0 t'| ≤ C * r * Δ

variable {β E E' E'' m H T r ν a C τ u κ t s t' s' σ D ε ε' : ℝ}

theorem motion_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) (hm : 0 < m) (hν : 0 < ν) :
    0 ≤ outputLip H T m ν ∧ 0 ≤ originalLip H T m ν := by
  have hC := hH.trans (ceiling_ge hH)
  have hL := coeffLip_nonneg hH T
  have hP := (gain_nonneg hH T).trans (gain_le_pairLip hH hT)
  have hF := factor_nonneg hC T
  have hA := activeSpeed_nonneg hC T
  unfold outputLip originalLip durationLip sectionCoeff sectionPair initialLip rootLip
  exact ⟨by positivity,by positivity⟩


variable [DecidableEq ι] {B A : Finset ι} {W L ρ d η : ι → ℝ}
  {P Q P' Q' x v y w X V Y U : ι → ℝ → ℝ} {i l : A}
  {z z' : Modal.Mark.Chart ↥A}

theorem Bounds.twin_at (h : Bounds β E m H T ν a C)
    (p : Band B A β H T r W L ρ d η)
    (q : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l z t s)
    (q' : StoppedAt B A β H T r E E'' σ τ u κ ν W ρ d η P' Q' X V Y U i l z' t' s')
    (g : OnSection B A L x v X V i.val m D) :
    Twin (B ∪ A) B A β T r C (sectionDelta (B ∪ A) B β L x v X V D) ρ d x v X V t t' := by
  have hD := g.nonneg.trans (g.parts
    (fun _ hi => p.weight.nonneg _ (Finset.subset_union_left hi)) β).1
  have hT := p.window.time
  have hr := p.window.scale
  have hH := p.window.pos.le
  have ht := q.hit
  have hs := q'.hit
  have hx := q.actual
  have hX := q'.actual
  constructor
  · intro j hj k hk he
    have : Nonempty ↥(Icc (0:ℝ) T) := ⟨⟨0,left_mem_Icc.mpr hT⟩⟩
    have hq := g.parameter hx hX p.weight
    have hc : curveGap (B ∪ A) β T x X ≤
        sectionCoeff H T m * sectionDelta (B ∪ A) B β L x v X V D :=
      ciSup_le fun u => g.coeff hx hX p.weight u.property
    have hd := g.duration hx hX p.weight l.property ht hs
    obtain ⟨ho,hL⟩ := motion_nonneg hH hT g.positive ht.margin
    have hf : ‖sample A x v t - sample A X V t'‖ ≤
        outputLip H T m ν * sectionDelta (B ∪ A) B β L x v X V D := by
      apply state_le (mul_nonneg ho hD)
      intro i
      have hi := g.output hx hX p.weight l.property ht hs i.val i.property
      exact ⟨(le_amp_fst _ _).trans hi,(le_amp_snd _ _).trans hi⟩

    have hk₀ := (hx.damp j (Finset.subset_union_right hj)).trans_eq he
    have hext := (g.original hx hX p.weight l.property ht hs hk hk₀).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (p.freq _ hj) hL) hD)
    refine (add_le_add (add_le_add (add_le_add (add_le_add hq hc) hd) hf) hext).trans ?_
    simpa only [motionCost,add_mul] using mul_le_mul_of_nonneg_right h.motion hD
  · intro k hk hk₂ R
    exact (g.transfer hx hX p.weight l.property ht hs hk hk₂ R).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.passive (abs_nonneg _)) hD)
  · exact (g.loss hx hX p.weight l.property ht hs).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.damping hr) hD)

theorem Bounds.twin (h : Bounds β E m H T ν a C)
    (p : Band B A β H T r W L ρ d η)
    (q : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l z t s)
    (q' : StoppedAt B A β H T r E E'' σ τ u κ ν W ρ d η P' Q' X V Y U i l z' t' s')
    (g : Slice B W β H T r E E' σ m ε P Q)
    (g' : Slice B W β H T r E E'' σ m ε' P' Q')
    (hz : m^2 ≤ Modal.Mark.margin β E 0 0 i z)
    (hz' : m^2 ≤ Modal.Mark.margin β E 0 0 i z')
    (hD : 0 ≤ D) (hd : ∀ j, j ≠ i → ‖z j - z' j‖ ≤ D) :
    Twin (B ∪ A) B A β T r C (D + |E'-E''| + distance B L P Q P' Q') ρ d x v X V t t' := by
  have hs := q.toStartAt.section q'.toStartAt p g g' hz hz' hD hd
  rw [← q.toStartAt.delta q'.toStartAt p g g' hz hz' D]
  exact h.twin_at p q q' hs

end Damping.Arcs
