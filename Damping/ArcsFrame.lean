module

public import Damping.ArcsBox
public import Damping.ArcsPassive

@[expose] public section

/-!
# The mixed comparison from initial data

Two actual solutions have identical passive inputs. Compare each with
the undamped active system at the same reference parameter (β,E).
Neither the passive evolution nor a bound on any difference after the
initial time is part of the input.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff
open Kirchhoff.Cascade.ShortArcs (coords_le)

variable {ι : Type*} [DecidableEq ι]

/-- The error and increment are scaled separately. -/
structure Entry (ε D : ℝ) {J : Type*} [Fintype J]
    (f g y j : Modal.State J) : Prop where
  fit : ‖f-y‖ ≤ ε
  fit' : ‖g-j‖ ≤ ε
  gap : ‖f-g‖ ≤ D
  gap' : ‖y-j‖ ≤ D
  mixed : ‖f-g-(y-j)‖ ≤ ε * D

structure Frame (B A : Finset ι) (β H T r : ℝ) (W L ρ d η : ι → ℝ)
    (x v X V y w Y U : ι → ℝ → ℝ) : Prop where
  disjoint : Disjoint B A
  card : A.card ≤ 3
  first : Bounded (B ∪ A) β H T r W ρ d x v
  second : Bounded (B ∪ A) β H T r W ρ d X V
  ideal : Bounded A β H T 0 0 η 0 y w
  ideal' : Bounded A β H T 0 0 η 0 Y U
  weight : Scale (B ∪ A) H r W ρ d L
  active : ∀ i ∈ A, L i = 1
  approx : ∀ i ∈ A, |ρ i - η i| ≤ r
  slow : ∀ i ∈ B, |ρ i| ≤ H * r * W i
  fixed : ∀ i ∈ B, x i 0 = X i 0 ∧ v i 0 = V i 0

def frameSize (H T : ℝ) :=
  1 + activeCoeff (ceiling H) T * (2 + freezeFactor H T) + coeffLip H T * (6 * H)

variable {B A : Finset ι} {β H T r ε D t : ℝ} {W L ρ d η : ι → ℝ}
  {x v X V y w Y U : ι → ℝ → ℝ}

theorem frameSize_bounds (hH : 0 ≤ H) (hT : 0 ≤ T) :
    1 ≤ frameSize H T ∧
    activeCoeff (ceiling H) T * (2 + freezeFactor H T) ≤ frameSize H T ∧
    activeCoeff (ceiling H) T ≤ frameSize H T ∧
    coeffLip H T * (6 * H) ≤ frameSize H T := by
  have hc := activeCoeff_nonneg (hH.trans (ceiling_ge hH)) hT
  have hl := coeffLip_nonneg hH T
  have hf := freezeFactor_ge H hT
  have h₁ := le_mul_of_one_le_right hc (show 1 ≤ 2 + freezeFactor H T by linarith)
  have h₂ : 0 ≤ coeffLip H T * (6 * H) := by positivity
  unfold frameSize
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

omit [DecidableEq ι] in
theorem sample_deviation (h : ‖sample A x v 0 - sample A y w 0‖ ≤ ε)
    (i : ι) (hi : i ∈ A) : deviation x v y w i ≤ ε := by
  have hz := coords_le (sample A x v 0 - sample A y w 0) ⟨i, hi⟩
  exact amp_le (hz.1.trans h) (hz.2.trans h)


theorem Frame.freq (p : Frame B A β H T r W L ρ d η x v X V y w Y U)
    (i : ι) (hi : i ∈ A) : |ρ i| ≤ H := by
  simpa only [p.active i hi, mul_one] using p.weight.freq i (Finset.subset_union_right hi)

theorem Frame.damp (p : Frame B A β H T r W L ρ d η x v X V y w Y U)
    (i : ι) (hi : i ∈ A) : d i ≤ r := by
  simpa only [p.active i hi, mul_one] using p.weight.damp i (Finset.subset_union_right hi)

theorem Frame.actual_gap (p : Frame B A β H T r W L ρ d η x v X V y w Y U)
    (h : ‖sample A x v 0 - sample A X V 0‖ ≤ D) (ht : t ∈ Icc 0 T) :
    |stiffness (B ∪ A) β x t - stiffness (B ∪ A) β X t| ≤ frameSize H T * D := by
  have hD := (norm_nonneg _).trans h
  have hH := p.first.toWindow.pos.le
  have hL := coeffLip_nonneg hH T
  have ha := p.first.active_distance p.second Finset.subset_union_right p.card p.active
    hD (sample_deviation h)
  have hz : distance B L x v X V = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    simp [deviation, amp_eq, (p.fixed i hi).1, (p.fixed i hi).2]
  have hh := p.first.coeff_delta p.second p.weight ht
  rw [distance_union p.disjoint, hz, zero_add] at hh
  refine (hh.trans (mul_le_mul_of_nonneg_left ha hL)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (frameSize_bounds hH p.first.time).2.2.2 hD

theorem Frame.ideal_gap (p : Frame B A β H T r W L ρ d η x v X V y w Y U)
    (h : ‖sample A y w 0 - sample A Y U 0‖ ≤ D) (ht : t ∈ Icc 0 T) :
    |stiffness A β y t - stiffness A β Y t| ≤ frameSize H T * D := by
  have hD := (norm_nonneg _).trans h
  have he : |β-β| ≤ D := by simpa using hD
  have ha := ideal_aligned he hD (sample_deviation h) η T
  have hh := ha.coeff (p.ideal.ideal_active p.card) (p.ideal'.ideal_active p.card) ht
  exact hh.trans (mul_le_mul_of_nonneg_right
    (frameSize_bounds p.first.toWindow.pos.le p.first.time).2.2.1 hD)


theorem Bounded.ideal_gap (p : Bounded (B ∪ A) β H T r W ρ d x v)
    (q : Bounded A β H T 0 0 η 0 y w) (hBA : Disjoint B A) (hn : A.card ≤ 3)
    (hs : ∀ i ∈ B, |ρ i| ≤ H * r * W i) (hf : ∀ i ∈ A, |ρ i| ≤ H)
    (ha : ∀ i ∈ A, |ρ i - η i| ≤ r) (hd : ∀ i ∈ A, d i ≤ r)
    (hr : r ≤ ε) (hx : mass B x 0 ≤ ε)
    (h : ‖sample A x v 0 - sample A y w 0‖ ≤ ε) (ht : t ∈ Icc 0 T) :
    |stiffness (B ∪ A) β x t - stiffness A β y t| ≤ frameSize H T * ε := by
  have hε := p.scale.trans hr
  have hH := p.toWindow.pos.le
  have hA := p.active Finset.subset_union_right hn hf
  have hh := p.reference_aligned hBA hs ha hd hε (sample_deviation h) β
  have he := hh.coeff hA (q.ideal_active hn) ht
  have hb : stiffness B β x 0 - β = mass B x 0 := by rw [stiffness, add_sub_cancel_left]
  rw [hb, abs_of_nonneg (mass_nonneg _ _ _)] at he
  have hl := add_le_add (add_le_add (le_refl ε) hx)
    (mul_le_mul_of_nonneg_left hr (zero_le_one.trans (freezeFactor_ge H p.time)))
  have hu : ε + mass B x 0 + freezeFactor H T * r ≤ (2 + freezeFactor H T) * ε := by
    linarith only [hl]
  have hc := activeCoeff_nonneg (hH.trans (ceiling_ge hH)) p.time
  refine (he.trans (mul_le_mul_of_nonneg_left hu hc)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (frameSize_bounds hH p.time).2.1 hε

theorem Frame.fixed_X (p : Frame B A β H T r W L ρ d η x v X V y w Y U) :
    mass B X 0 = mass B x 0 :=
  Finset.sum_congr rfl fun i hi => by rw [(p.fixed i hi).1]

theorem Frame.scalar (p : Frame B A β H T r W L ρ d η x v X V y w Y U)
    (hr : r ≤ ε) (hx : mass B x 0 ≤ ε) (h : Entry ε D
      (sample A x v 0) (sample A X V 0) (sample A y w 0) (sample A Y U 0)) :
    ScalarBox T (frameSize H T * ε) (frameSize H T * D)
      (curve (B ∪ A) β T x) (curve (B ∪ A) β T X) (curve A β T y) (curve A β T Y) := by
  have hH := p.first.toWindow.pos.le
  have hF := zero_le_one.trans (frameSize_bounds hH p.first.time).1
  have hX := p.fixed_X.trans_le hx
  refine ⟨mul_nonneg hF (p.first.scale.trans hr), mul_nonneg hF ((norm_nonneg _).trans h.gap),
    ?_, ?_, ?_, ?_⟩
  all_goals intro t ht; simp only [curve, extend_eq _ ht]
  · exact p.first.ideal_gap p.ideal p.disjoint p.card p.slow p.freq p.approx p.damp hr hx h.fit ht
  · exact p.second.ideal_gap p.ideal' p.disjoint p.card p.slow p.freq p.approx p.damp
      hr hX h.fit' ht
  · exact p.actual_gap h.gap ht
  · exact p.ideal_gap h.gap' ht


theorem Frame.box (p : Frame B A β H T r W L ρ d η x v X V y w Y U)
    (hr : r ≤ ε) (hx : mass B x 0 ≤ ε) (h : Entry ε D
      (sample A x v 0) (sample A X V 0) (sample A y w 0) (sample A Y U 0)) :
    Box (traceBound (ceiling H) T) T (frameSize H T * ε) (frameSize H T * D)
      (onSet A ρ) (onSet A d) (onSet A η)
      (curve (B ∪ A) β T x) (curve (B ∪ A) β T X) (curve A β T y) (curve A β T Y)
      (sample A x v) (sample A X V) (sample A y w) (sample A Y U) := by
  have hf := (frameSize_bounds p.first.toWindow.pos.le p.first.time).1
  have hε := le_mul_of_one_le_left (p.first.scale.trans hr) hf
  have hD := le_mul_of_one_le_left ((norm_nonneg _).trans h.gap) hf
  refine ⟨p.scalar hr hx h, p.first.trace Finset.subset_union_right p.card p.freq,
    p.second.trace Finset.subset_union_right p.card p.freq, p.ideal.trace_ideal p.card,
    p.ideal'.trace_ideal p.card, fun i => (p.approx _ i.property).trans (hr.trans hε), ?_,
    h.fit.trans hε, h.fit'.trans hε, h.gap.trans hD, h.gap'.trans hD,
    h.mixed.trans (mul_le_mul hε hD ((norm_nonneg _).trans h.gap)
      ((p.first.scale.trans hr).trans hε))⟩
  intro i
  rw [onSet, abs_of_nonneg (p.first.damp i.val (Finset.subset_union_right i.property))]
  exact (p.damp i.val i.property).trans (hr.trans hε)

theorem Frame.offset (p : Frame B A β H T r W L ρ d η x v X V y w Y U)
    (h : ‖sample A x v 0 - sample A X V 0‖ ≤ D) (ht : t ∈ Icc 0 T) :
    |(curve (B ∪ A) β T x t - Modal.coeff 0 (sample A x v t)) -
      (curve (B ∪ A) β T X t - Modal.coeff 0 (sample A X V t)) -
      ((curve A β T y t - Modal.coeff 0 (sample A y w t)) -
       (curve A β T Y t - Modal.coeff 0 (sample A Y U t)))| ≤
      passiveLip H T * r * (frameSize H T * D) := by
  have hF := zero_le_one.trans (frameSize_bounds p.first.toWindow.pos.le p.first.time).1
  have hz := p.first.fixed_passive p.second Finset.subset_union_left p.slow p.fixed
    (mul_nonneg hF ((norm_nonneg _).trans h)) (fun _ hu => p.actual_gap h hu) ht
  simp only [curve, extend_eq _ ht, sample_coeff, stiffness, mass_union p.disjoint,
    ← add_assoc, add_sub_cancel_right, add_sub_add_left_eq_sub, sub_self, sub_zero]
  exact hz.1

end Damping.Arcs
