module

public import Kirchhoff.Gevrey.ActiveInverseEstimate
public import Kirchhoff.Gevrey.ActiveInverseTrial
public import Kirchhoff.Gevrey.Pattern
public import Kirchhoff.Gevrey.ScaleDecay
public import Kirchhoff.Gevrey.ScaleWindow

@[expose] public section

/-!
# Active inverse for a fixed periodic pattern

A single projection margin and a single lower threshold on all lengths
give the comparison estimate and the continuous solve. Only existence
uses the waiting window. In particular a comparison may terminate on a
shorter artificial half-stay.
-/

noncomputable section

namespace Kirchhoff.Gevrey.ActiveInverse

open Cascade Cascade.Trial Cascade.Trial.Active Cascade.EdgeTypes Cascade.MarkedFrames
open Cascade.Gluing (Pair)
open Filter
open scoped Classical

variable {B : Box} {K J R N : ℕ} {w : ℕ → ℕ} {η ρ C b : ℝ}
    (p : Pattern B K)

/-- The nominal endpoint error has a vanishing prefactor after both
the exponential depth weight and the internal radius are removed. -/
theorem eventually_endpoints (hb : 0 < b) :
    ∀ᶠ J : ℕ in atTop, ∀ (R N : ℕ) (w : ℕ → ℕ), Causal.Window K (B.base J) w →
      EndpointSmall (p.data J R N w) (b * Scale.eps J) := by
  obtain ⟨M,hM,hconv⟩ := EdgeSampling.converges p.family.continued p.family.rate
  have hd : 0 < b/(M+1) := by positivity
  filter_upwards [Scale.eventually_point_small B.ha B.hshift B.hratio
    (sub_pos.mpr B.hαμ) zero_lt_one 1 0 hd] with J h
  intro R N w hw s hs i hi ho
  have href : Residual.ReferenceDecay (p.data J R N w) B.μ M :=
    Reference.decay (kind_card p.p p.tag) (p.family.joined N) p.family.left p.family.right hconv
  refine (href s hs i hi ho).trans ?_
  have hgap : 0 < B.μ - B.α := sub_pos.mpr B.hαμ
  have hpt := h (chart s / 4)
  simp only [pow_zero,one_pow,one_mul,pow_one,Scale.rad] at hpt
  have hsmall : Real.exp (-(B.μ-B.α) * w (chart s)) ≤ b/(M+1) * Scale.eps J :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Scale.window_lower hw (chart s))
      (neg_nonpos.mpr hgap.le))).trans hpt
  have hbound : M * Real.exp (-(B.μ-B.α) * w (chart s)) ≤ b * Scale.eps J := by
    apply (mul_le_mul_of_nonneg_right (show M ≤ M+1 by linarith)
      (Real.exp_pos _).le).trans
    apply (mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ M+1)).trans_eq
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity : M+1 ≠ 0)]
  calc
    M * Real.exp (-B.μ * w (chart s)) =
        M * Real.exp (-(B.μ-B.α) * w (chart s)) * Real.exp (-B.α * w (chart s)) := by
          rw [mul_assoc,← Real.exp_add]
          congr 2
          ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le


/-- At each external endpoint the entire corrected coordinate fits in
the fourth power of the passive radius. -/
theorem endpoint_fourth (hJ : 1 ≤ J) (hε : 2 * Scale.eps J ≤ 1)
    (hw : Causal.Window K (B.base J) w) (R : ℕ) (s : Node N w) (hs : Endpoint s)
    (i : Mode N) (hi : i.val ∈ activeAt (edge s)) (he : i.val ∉ supportAt (chart s)) :
    2 * (p.data J R N w).scale s i ≤ B.rad J i.val.1 ^ 4 := by
  rw [support_chart,Finset.mem_insert,Finset.mem_singleton,not_or] at he
  have hj : i.val.1 ≤ gen s + 1 := by
    unfold gen
    rcases mem_active_generation hi with h | h <;> omega
  have hmono := Scale.H_mono B.ha B.hshift B.hratio J
  have hl : B.H J i.val.1 ≤ 2*B.a*w (chart s) :=
    (hmono hj).trans ((Scale.H_next B.ha B.hshift B.hratio hJ _).trans
      (mul_le_mul_of_nonneg_left
        ((hmono (Residual.gen_le_chart s)).trans (Scale.window_lower hw (chart s)))
        (mul_nonneg (by norm_num) B.ha₀.le)))
  rw [Data.scale,ite_eq_right he.2,depth_endpoint hs,← mul_assoc]
  apply (mul_le_of_le_one_left (Real.exp_pos _).le hε).trans
  rw [Scale.rad_pow,Scale.rad,Real.exp_le_exp]
  change -B.α * (w (chart s) : ℝ) ≤ -((4:ℕ) * B.r) * B.H J i.val.1
  push_cast
  rw [neg_mul,neg_mul,neg_le_neg_iff]
  apply (mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num) B.hr.le)).trans_eq
  unfold Box.r
  have ha := B.ha₀
  field_simp
  ring

theorem endpoint_radius (hJ : 1 ≤ J) (hε : 2 * Scale.eps J ≤ 1)
    (hw : Causal.Window K (B.base J) w) (R : ℕ) (s : Node N w) (hs : Endpoint s)
    (i : Mode N) (hi : i.val ∈ activeAt (edge s)) (he : i.val ∉ supportAt (chart s)) :
    2 * (p.data J R N w).scale s i ≤ (p.data J R N w).R i.val.1 := by
  apply (endpoint_fourth p hJ hε hw R s hs i hi he).trans
  exact pow_le_of_le_one (Scale.rad_pos ..).le (Scale.rad_le_one B.hr.le _ _ _ _) (by decide)

/-- Every trial in the box, including the trial used to compute the
boundary rows, has small exterior endpoints. -/
theorem trial_fourth (hJ : 1 ≤ J) (hε : 2 * Scale.eps J ≤ 1)
    (hw : Causal.Window K (B.base J) w) (href : (p.data J R N w).EndpointBounds)
    {x : Table N w Pair} (hx : x ∈ (p.data J R N w).box) (s : Node N w) (hs : Endpoint s)
    (i : Mode N) (hi : i.val ∈ activeAt (edge s)) (he : i.val ∉ supportAt (chart s)) :
    ‖x s i‖ ≤ B.rad J i.val.1 ^ 4 := by
  apply le_trans _ (endpoint_fourth p hJ hε hw R s hs i hi he)
  rw [support_chart,Finset.mem_insert,Finset.mem_singleton,not_or] at he
  have hz := href s hs i hi he.1
  rw [ite_eq_right he.2,zero_sub,norm_neg] at hz
  rw [two_mul]
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add ((p.data J R N w).active hx s i hi he.1) hz)


/-- Physical trial correction for arbitrary projected lines and forcing
on the trial box. Keep the profile correction as well as its physical
image, including the two equations at the global ends. -/
def Solvable (J R N : ℕ) (w : ℕ → ℕ) (η ρ : ℝ) : Prop :=
  let D := p.data J R N w
  ∀ (Φ : Table N w Pair → Boundary N w)
    (r : Table N w Pair → Wiring.Table w (kind p.p p.tag) S),
  ContinuousOn Φ D.box → ContinuousOn r D.box →
  (∀ x ∈ D.box, ∀ s i v, ‖Φ x s i v‖ ≤ ‖v‖) →
  (∀ x ∈ D.box, Close p.route (Φ x) η) →
  (∀ x ∈ D.box, Wiring.ResidualBound I B.α 0 0 (r x) (ρ * Scale.eps J)) →
  ∃ (u : Table N w Pair → Wiring.Table w (kind p.p p.tag) S)
    (c : Table N w Pair → Table N w Pair), ContinuousOn u D.box ∧
    ContinuousOn c D.box ∧ ∀ x ∈ D.box,
      c x = corrected I (kind_card p.p p.tag) D (u x) ∧
      Solution I (frames p.P) (frames p.Q) B.α (Scale.eps J) p.jac
        (rowsOf I (kind_card p.p p.tag) (Φ x)) (targetsOf I (kind_card p.p p.tag) D (Φ x))
        (gap D) (r x) (u x) ∧
      ActiveBounds D (c x) ∧ SelectedOf (Φ x) (c x) ∧
      (∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
        i.val ∉ supportAt (chart s) → ‖c x s i‖ ≤ B.rad J i.val.1 ^ 4)

/-- No window condition is imposed in comparison estimates. The last
half-stay may be cut short. -/
def Estimate (η : ℝ) (n : ℕ) (C : ℝ) : Prop :=
  ∀ (N : ℕ) (w : ℕ → ℕ), (∀ m, n ≤ w m) →
    ∀ (Φ : Boundary N w) (u : Wiring.Table w (kind p.p p.tag) S) (b : ℝ),
    Close p.route Φ η → 0 ≤ b →
    Defects I (frames p.P) (frames p.Q) p.jac (rowsOf I (kind_card p.p p.tag) Φ) u b →
      ‖u‖ ≤ C*b

/-- Uniform constants chosen before J, R, N, the waiting counts,
the trial table, the boundary forms and the nonlinear forcing. -/
theorem uniform :
    ∃ (η ρ : ℝ) (n : ℕ) (C : ℝ), 0 < η ∧ 0 < ρ ∧ 0 < C ∧ Estimate p η n C ∧
    ∀ᶠ J : ℕ in atTop, ∀ (R N : ℕ) (w : ℕ → ℕ), Causal.Window K (B.base J) w →
      (p.data J R N w).EndpointBounds ∧ Solvable p J R N w η ρ := by
  have hp := p.family.profiles
  obtain ⟨η,hη,hl,hr⟩ := finite_margins hp.hyper_left hp.hyper_right
  have hη' : 0 < η/4 := by positivity
  obtain ⟨na,ρ,hρ,hs⟩ := solve (L := frames p.P) (R := frames p.Q)
    hp.kernel hp.left hp.right B.hα.le B.hαμ hη' I
  obtain ⟨n,C,hC,he⟩ := estimate (L := frames p.P) (R := frames p.Q)
    hp.kernel hp.left hp.right B.hμ hη' I
  refine ⟨η,ρ,n,C,hη,hρ,hC,?_,?_⟩
  · intro N w hw Φ u b hΦ hb hd
    have hg := p.family.geometry N w
    exact he N w (kind p.p p.tag) hw (shared I hg.shared) _ u b
      (hΦ.projectionGap (kind_card p.p p.tag) hg hp hη hl hr) hb hd
  let b := min 1 (ρ/2)
  have hb : 0 < b := lt_min zero_lt_one (by positivity)
  filter_upwards [eventually_ge_atTop na, eventually_ge_atTop 1,
    Scale.eventually_eps 2 zero_lt_one, eventually_endpoints p hb] with J hna hJ hε hend
  intro R N w hw
  let D := p.data J R N w
  have hsmall := hend R N w hw
  have hpos := Scale.eps_pos J
  have hbb := (mul_pos hb hpos).le
  have hεb : b * Scale.eps J ≤ Scale.eps J :=
    mul_le_of_le_one_left hpos.le (min_le_left ..)
  have hρb : 2 * (b * Scale.eps J) ≤ ρ * Scale.eps J := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [show b ≤ ρ/2 from min_le_right ..]) hpos.le
  have hbρ : b * Scale.eps J ≤ ρ * Scale.eps J := by linarith
  have href : D.EndpointBounds := hsmall.endpoints B.hα.le rfl hbb hεb
  refine ⟨href,?_⟩
  intro Φ r hΦ hr' hnorm hclose hres
  have hmin (m : ℕ) : na ≤ w m :=
    hna.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (Scale.window_ge B.ha B.hshift B.hratio hw m))
  have hg := p.family.geometry N w
  have hshare := shared I hg.shared
  have hc := kind_card (N := N) p.p p.tag
  obtain ⟨q,hq,hq'⟩ := hs N w (kind p.p p.tag) hmin hshare D.box
    (fun x => rowsOf I hc (Φ x.val)) (fun x => targetsOf I hc D (Φ x.val)) (fun _ => gap D)
    (fun x => r x.val) (Scale.eps J)
    ((rowsOf_continuous I hc).comp hΦ.domRestrict)
    ((targetsOf_continuous I hc D).comp hΦ.domRestrict) continuous_const
    hr'.domRestrict hpos.le
    (fun x => (hclose _ x.property).projectionGap hc hg hp hη hl hr)
    (fun x => hsmall.endBound hc hbρ (hnorm _ x.property))
    (fun _ => hsmall.jumps B.hα.le hbb hρb) (fun x => hres _ x.property)
  refine ⟨lift q,fun x => corrected I hc D (lift q x),lift_continuousOn hq,
    corrected_lift_continuousOn I hc hq,?_⟩
  intro x hx
  have hsol := hq' ⟨x,hx⟩
  simp only [lift_apply q hx]
  refine ⟨rfl,hsol,hsol.activeBounds hc rfl href (endpoint_radius p hJ hε hw R),
    hsol.selected hc,?_⟩
  intro s hs i hi he
  exact (hsol.exterior hc rfl href s hs i hi he).trans (endpoint_fourth p hJ hε hw R s hs i hi he)

/-- Existence alone, for the Brouwer construction. -/
theorem eventually_solve :
    ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧
    ∀ᶠ J : ℕ in atTop, ∀ (R N : ℕ) (w : ℕ → ℕ), Causal.Window K (B.base J) w →
      (p.data J R N w).EndpointBounds ∧ Solvable p J R N w η ρ := by
  obtain ⟨η,ρ,_,_,hη,hρ,_,_,h⟩ := uniform p
  exact ⟨η,ρ,hη,hρ,h⟩

#print axioms solve
#print axioms estimate
#print axioms eventually_endpoints
#print axioms trial_fourth
#print axioms uniform
#print axioms eventually_solve

end Kirchhoff.Gevrey.ActiveInverse
