module

public import Kirchhoff.Dynamics.Lift
public import Kirchhoff.Dynamics.Passive
public import Kirchhoff.Dynamics.SmoothFlow

@[expose] public section

/-!
# Tangent and passive columns of a finite trajectory

A passive pair at arbitrary frequency is realized as the variation of an
adjoined mode whose unperturbed position and velocity vanish identically.
The added frequency need not be distinct from the existing ones.
-/

noncomputable section

open scoped ContDiff

namespace Kirchhoff.Modal

universe u

variable {ι : Type u} [Fintype ι]

/-- The first variation with respect to the initial state in a specified direction. -/
def flowTangent (β : ℝ) (h : ι → ℝ) (x v : State ι) (t : ℝ) : State ι :=
  fderiv ℝ (fun y => flow β h y t) x v

@[simp] theorem flowTangent_zero (β : ℝ) (h : ι → ℝ) (x v : State ι) :
    flowTangent β h x v 0 = v := by
  rw [flowTangent, show (fun y => flow β h y 0) = id from funext (flow_zero β h), fderiv_id]
  rfl

theorem hasDerivAt_flowTangent (β : ℝ) (h : ι → ℝ) (x v : State ι) (t : ℝ) :
    HasDerivAt (flowTangent β h x v)
      (variation β h (flow β h x t) (flowTangent β h x v t)) t := by
  rw [← fderiv_field_apply]
  exact hasDerivAt_variation β h x v t

theorem contDiff_flowTangent (β : ℝ) (h : ι → ℝ) (x v : State ι) :
    ContDiff ℝ ∞ (flowTangent β h x v) :=
  contDiff_variation β h x v

/-- Ambient frequencies for the original system and an extra oscillator. -/
def withFrequency (h : ι → ℝ) (r : ℝ) (j : Option ι) : ℝ :=
  j.elim r h

/-- Perturb only the extra oscillator. -/
def normalDirection (ι : Type u) (p : ℝ × ℝ) : State (Option ι) :=
  (fun j => j.elim p.1 (fun _ => 0), fun j => j.elim p.2 (fun _ => 0))

/-- The two components of the passive phase at time `t` are position and
velocity divided by frequency. This prescription also works at frequency zero. -/
def passiveColumn (β : ℝ) (h : ι → ℝ) (z : State ι) (r : ℝ) (p : ℝ × ℝ) (t : ℝ) :
    ℝ × ℝ :=
  let u := flowTangent β (withFrequency h r) (liftState .some z) (normalDirection ι p) t
  (u.1 none, u.2 none)

@[simp] theorem passiveColumn_zero (β : ℝ) (h : ι → ℝ) (z : State ι) (r : ℝ) (p : ℝ × ℝ) :
    passiveColumn β h z r p 0 = p := by
  simp only [passiveColumn, flowTangent_zero]
  rfl

/-- On the orbit of the zero extension the rank-one correction to the
variational operator has vanishing component at the extra coordinate. -/
theorem hasDerivAt_passiveColumn (β : ℝ) (h : ι → ℝ) (z : State ι)
    (r : ℝ) (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (passiveColumn β h z r p)
      (r * (passiveColumn β h z r p t).2,
       -r * coeff β (flow β h z t) * (passiveColumn β h z r p t).1) t := by
  have dh := hasDerivAt_flowTangent β (withFrequency h r) (liftState .some z)
    (normalDirection ι p) t
  rw [flow_lift .some (h := h) (fun i => rfl)] at dh
  have dx := hasDerivAt_pi.mp (hasFDerivAt_fst.comp_hasDerivAt t dh) none
  have dv := hasDerivAt_pi.mp (hasFDerivAt_snd.comp_hasDerivAt t dh) none
  have hnone : (none : Option ι) ∉ Set.range (Function.Embedding.some (α := ι)) := by
    rintro ⟨i,hi⟩
    change some i = none at hi
    cases hi
  refine dx.prodMk (dv.congr_deriv ?_)
  have snd_apply (w : State (Option ι)) : (ContinuousLinearMap.snd ℝ _ _) w = w.2 := rfl
  simp only [variation, snd_apply, coeff_liftState,
    liftState_fst_zero .some (flow β h z t) hnone,
    mul_zero, add_zero, passiveColumn]
  exact (mul_assoc (-r) _ _).symm

theorem contDiff_passiveColumn (β : ℝ) (h : ι → ℝ) (z : State ι) (r : ℝ) (p : ℝ × ℝ) :
    ContDiff ℝ ∞ (passiveColumn β h z r p) := by
  have hu := contDiff_flowTangent β (withFrequency h r) (liftState .some z)
    (normalDirection ι p)
  exact (contDiff_pi.mp hu.fst none).prodMk (contDiff_pi.mp hu.snd none)

theorem passiveColumn_solves (β : ℝ) (h : ι → ℝ) (z : State ι) (r : ℝ) (p : ℝ × ℝ)
    (a b : ℝ) :
    Passive.Solves r (fun s => coeff β (flow β h z s))
      (fun s => (passiveColumn β h z r p s).1) (fun s => (passiveColumn β h z r p s).2) a b := by
  intro t _
  have d := hasDerivAt_passiveColumn β h z r p t
  have hx := hasFDerivAt_fst.comp_hasDerivAt t d
  have hv := hasFDerivAt_snd.comp_hasDerivAt t d
  exact ⟨hx, hv⟩

/-- The full initial-state differential, evaluated on a varying tangent,
depends smoothly on the coefficient, frequencies, state, tangent and time. -/
theorem contDiff_flowTangent_joint :
    ContDiff ℝ ∞ (fun z : (((ℝ × (ι → ℝ)) × State ι) × State ι) × ℝ =>
      flowTangent z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2) := by
  have h : ContDiff ℝ ∞ (Function.uncurry
      (fun (z : (((ℝ × (ι → ℝ)) × State ι) × State ι) × ℝ) (x : State ι) =>
        flow z.1.1.1.1 z.1.1.1.2 x z.2)) :=
    contDiff_flow_joint.comp ((contDiff_fst.fst.fst.fst.prodMk contDiff_snd).prodMk
      contDiff_fst.snd)
  exact h.fderiv_apply contDiff_fst.fst.snd contDiff_fst.snd (by simp)

section SmoothParameters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ∞ω} {β r t : E → ℝ} {h : E → ι → ℝ} {z w : E → State ι} {p : E → ℝ × ℝ}

theorem contDiff_flowTangent_comp (hn : n ≤ ∞)
    (hβ : ContDiff ℝ n β) (hh : ContDiff ℝ n h) (hz : ContDiff ℝ n z)
    (hw : ContDiff ℝ n w) (ht : ContDiff ℝ n t) :
    ContDiff ℝ n (fun a => flowTangent (β a) (h a) (z a) (w a) (t a)) := by
  have h' := ((contDiff_flowTangent_joint (ι := ι)).of_le hn).comp
    ((((hβ.prodMk hh).prodMk hz).prodMk hw).prodMk ht)
  exact h'

private theorem contDiff_lift_some (hz : ContDiff ℝ n z) :
    ContDiff ℝ n (fun a => liftState .some (z a)) := by
  have hnone : (none : Option ι) ∉ Set.range (Function.Embedding.some (α := ι)) := by
    rintro ⟨i,hi⟩
    change some i = none at hi
    cases hi
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    rintro (_ | i)
    · change ContDiff ℝ n (fun a => (liftState .some (z a)).1 none)
      simp only [fun a => liftState_fst_zero .some (z a) hnone]
      exact contDiff_const
    · change ContDiff ℝ n (fun a => (liftState .some (z a)).1 (Function.Embedding.some i))
      simp only [liftState_fst]
      exact contDiff_pi.mp hz.fst i
  · apply contDiff_pi.mpr
    rintro (_ | i)
    · change ContDiff ℝ n (fun a => (liftState .some (z a)).2 none)
      simp only [fun a => liftState_snd_zero .some (z a) hnone]
      exact contDiff_const
    · change ContDiff ℝ n (fun a => (liftState .some (z a)).2 (Function.Embedding.some i))
      simp only [liftState_snd]
      exact contDiff_pi.mp hz.snd i

/-- Smooth dependence of a passive update. The parameter may enter the
active orbit as well as the passive frequency and flight time. -/
theorem contDiff_passiveColumn_comp (hn : n ≤ ∞)
    (hβ : ContDiff ℝ n β) (hh : ContDiff ℝ n h) (hz : ContDiff ℝ n z)
    (hr : ContDiff ℝ n r) (hp : ContDiff ℝ n p) (ht : ContDiff ℝ n t) :
    ContDiff ℝ n (fun a => passiveColumn (β a) (h a) (z a) (r a) (p a) (t a)) := by
  have hf : ContDiff ℝ n (fun a => withFrequency (h a) (r a)) := by
    apply contDiff_pi.mpr
    rintro (_ | i)
    · exact hr
    · exact contDiff_pi.mp hh i
  have hv : ContDiff ℝ n (fun a => normalDirection ι (p a)) := by
    apply ContDiff.prodMk
    · apply contDiff_pi.mpr
      rintro (_ | i)
      · exact hp.fst
      · exact contDiff_const
    · apply contDiff_pi.mpr
      rintro (_ | i)
      · exact hp.snd
      · exact contDiff_const
  have hu := contDiff_flowTangent_comp hn hβ hf (contDiff_lift_some hz) hv ht
  exact (contDiff_pi.mp hu.fst none).prodMk (contDiff_pi.mp hu.snd none)

end SmoothParameters

theorem contDiff_passiveColumn_joint :
    ContDiff ℝ ∞ (fun z : (((ℝ × (ι → ℝ)) × State ι) × (ℝ × (ℝ × ℝ))) × ℝ =>
      passiveColumn z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2.1 z.1.2.2 z.2) :=
  contDiff_passiveColumn_comp le_rfl contDiff_fst.fst.fst.fst contDiff_fst.fst.fst.snd
    contDiff_fst.fst.snd contDiff_fst.snd.fst contDiff_fst.snd.snd contDiff_snd

theorem continuous_passiveColumn_comp {X : Type*} [TopologicalSpace X]
    {β r t : X → ℝ} {h : X → ι → ℝ} {z : X → State ι} {p : X → ℝ × ℝ}
    (hβ : Continuous β) (hh : Continuous h) (hz : Continuous z)
    (hr : Continuous r) (hp : Continuous p) (ht : Continuous t) :
    Continuous (fun a => passiveColumn (β a) (h a) (z a) (r a) (p a) (t a)) := by
  have h' := (contDiff_passiveColumn_joint (ι := ι)).continuous.comp
    ((((hβ.prodMk hh).prodMk hz).prodMk (hr.prodMk hp)).prodMk ht)
  exact h'

/-- The passive transfer in the operator norm on phase pairs. Its two
columns start at `(1,0)` and `(0,1)` along one and the same trajectory. -/
def passiveTransfer (β : ℝ) (h : ι → ℝ) (z : State ι) (r t : ℝ) :
    (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (passiveColumn β h z r (1,0) t) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (passiveColumn β h z r (0,1) t)

private theorem continuous_along (β : ℝ) (h : ι → ℝ) (z : State ι) :
    Continuous (fun s => coeff β (flow β h z s)) :=
  (contDiff_coeff β 1).continuous.comp (contDiff_flow β h z).continuous

/-- The linear map agrees with the column defined by differentiating
in an arbitrary initial direction. -/
theorem passiveTransfer_apply (β : ℝ) (h : ι → ℝ) (z : State ι) (r t : ℝ) (p : ℝ × ℝ) :
    passiveTransfer β h z r t p = passiveColumn β h z r p t := by
  have hd := (passiveColumn_solves β h z r (1,0) 0 t).combine
    (passiveColumn_solves β h z r (0,1) 0 t) p.1 p.2
  have hp := hd.unique (passiveColumn_solves β h z r p 0 t)
    (continuous_along β h z).continuousOn (by simp) (by simp) t Set.right_mem_uIcc
  exact Prod.ext hp.1 hp.2

/-- The external output remains homogeneous in its own initial pair,
even when that pair affects the coefficient along the full trajectory. -/
theorem passiveTransfer_flow (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι) (t : ℝ) :
    passiveTransfer β h z (h i) t (z.1 i, z.2 i) =
      ((flow β h z t).1 i, (flow β h z t).2 i) := by
  rw [passiveTransfer_apply]
  have hi : Passive.Solves (h i) (fun s => coeff β (flow β h z s))
      (fun s => (flow β h z s).1 i) (fun s => (flow β h z s).2 i) 0 t := by
    intro s _
    have d := hasDerivAt_field_iff.mp (hasDerivAt_flow β h z s)
    exact ⟨d.1 i, d.2 i⟩
  have he := (passiveColumn_solves β h z (h i) (z.1 i,z.2 i) 0 t).unique hi
    (continuous_along β h z).continuousOn (by simp) (by simp) t Set.right_mem_uIcc
  exact Prod.ext he.1 he.2

theorem contDiff_passiveTransfer_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} {β r t : E → ℝ} {h : E → ι → ℝ} {z : E → State ι}
    (hn : n ≤ ∞) (hβ : ContDiff ℝ n β) (hh : ContDiff ℝ n h) (hz : ContDiff ℝ n z)
    (hr : ContDiff ℝ n r) (ht : ContDiff ℝ n t) :
    ContDiff ℝ n (fun a => passiveTransfer (β a) (h a) (z a) (r a) (t a)) := by
  have hcol (p : ℝ × ℝ) := contDiff_passiveColumn_comp hn hβ hh hz hr
    (contDiff_const (c := p)) ht
  exact ((contDiff_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight
    (hcol (1,0))).add ((contDiff_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight
    (hcol (0,1)))

theorem contDiff_passiveTransfer_joint :
    ContDiff ℝ ∞ (fun z : (((ℝ × (ι → ℝ)) × State ι) × ℝ) × ℝ =>
      passiveTransfer z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2) :=
  contDiff_passiveTransfer_comp le_rfl contDiff_fst.fst.fst.fst contDiff_fst.fst.fst.snd
    contDiff_fst.fst.snd contDiff_fst.snd contDiff_snd

theorem continuous_passiveTransfer_comp {X : Type*} [TopologicalSpace X]
    {β r t : X → ℝ} {h : X → ι → ℝ} {z : X → State ι}
    (hβ : Continuous β) (hh : Continuous h) (hz : Continuous z)
    (hr : Continuous r) (ht : Continuous t) :
    Continuous (fun a => passiveTransfer (β a) (h a) (z a) (r a) (t a)) := by
  have h' := (contDiff_passiveTransfer_joint (ι := ι)).continuous.comp
    ((((hβ.prodMk hh).prodMk hz).prodMk hr).prodMk ht)
  exact h'

@[simp] theorem passiveTransfer_zero (β : ℝ) (h : ι → ℝ) (z : State ι) (r : ℝ) :
    passiveTransfer β h z r 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  apply ContinuousLinearMap.ext
  intro p
  rw [passiveTransfer_apply, passiveColumn_zero]
  rfl

/-- The determinant in phase coordinates is one for each signed time. -/
theorem passiveTransfer_det (β : ℝ) (h : ι → ℝ) (z : State ι) (r t : ℝ) :
    let T := passiveTransfer β h z r t
    (T (1,0)).1 * (T (0,1)).2 - (T (1,0)).2 * (T (0,1)).1 = 1 := by
  simp only [passiveTransfer_apply]
  simpa only [Passive.det, passiveColumn_zero, zero_mul, one_mul, sub_zero] using
    Passive.det_constant (passiveColumn_solves β h z r (1,0) 0 t)
      (passiveColumn_solves β h z r (0,1) 0 t)

/-- Concatenation uses the base point reached by the first flight. -/
theorem passiveTransfer_add (β : ℝ) (h : ι → ℝ) (z : State ι) (r s t : ℝ) :
    passiveTransfer β h z r (s + t) =
      (passiveTransfer β h (flow β h z s) r t).comp (passiveTransfer β h z r s) := by
  apply ContinuousLinearMap.ext
  intro p
  rw [ContinuousLinearMap.comp_apply, passiveTransfer_apply, passiveTransfer_apply,
    passiveTransfer_apply]
  have hu : Passive.Solves r (fun a => coeff β (flow β h (flow β h z s) a))
      (fun a => (passiveColumn β h z r p (s + a)).1)
      (fun a => (passiveColumn β h z r p (s + a)).2) 0 t := by
    intro a _
    have hd := (hasDerivAt_passiveColumn β h z r p (s + a)).comp_const_add s a
    rw [flow_add] at hd
    have hx := hasFDerivAt_fst.comp_hasDerivAt a hd
    have hv := hasFDerivAt_snd.comp_hasDerivAt a hd
    exact ⟨hx, hv⟩
  have he := hu.unique (passiveColumn_solves β h (flow β h z s) r
    (passiveColumn β h z r p s) 0 t) (continuous_along β h _).continuousOn
      (by simp) (by simp) t Set.right_mem_uIcc
  exact Prod.ext he.1 he.2

/-- Changing signs of complete modal pairs leaves every passive transfer
unchanged. In particular the transfer is even in any one such pair. -/
theorem passiveTransfer_reflect {e : ι → ℝ} (he : ∀ i, e i ^ 2 = 1)
    (β : ℝ) (h : ι → ℝ) (z : State ι) (r t : ℝ) :
    passiveTransfer β h (reflectPairs e z) r t = passiveTransfer β h z r t := by
  apply ContinuousLinearMap.ext
  intro p
  rw [passiveTransfer_apply, passiveTransfer_apply]
  have hc : (fun s => coeff β (flow β h (reflectPairs e z) s)) =
      fun s => coeff β (flow β h z s) := by
    funext s
    rw [flow_reflect he, coeff_reflect he]
  have hu := passiveColumn_solves β h (reflectPairs e z) r p 0 t
  rw [hc] at hu
  have hout := hu.unique (passiveColumn_solves β h z r p 0 t)
    (continuous_along β h z).continuousOn (by simp) (by simp) t Set.right_mem_uIcc
  exact Prod.ext hout.1 hout.2

/-- Backward transport is inverse to forward transport on the same flight. -/
theorem passiveTransfer_reverse (β : ℝ) (h : ι → ℝ) (z : State ι) (r t : ℝ)
    (p : ℝ × ℝ) :
    passiveTransfer β h (flow β h z t) r (-t) (passiveTransfer β h z r t p) = p := by
  rw [← ContinuousLinearMap.comp_apply, ← passiveTransfer_add, add_neg_cancel,
    passiveTransfer_zero]
  rfl

/-- The full return section may have a different dimension on the two
sides of a join. A fixed passive pair sees only the common coefficient. -/
theorem passiveTransfer_congr {κ : Type*} [Fintype κ] {β γ : ℝ}
    {h : ι → ℝ} {H : κ → ℝ} {z : State ι} {Z : State κ}
    (hc : ∀ s, coeff β (flow β h z s) = coeff γ (flow γ H Z s)) (r t : ℝ) :
    passiveTransfer β h z r t = passiveTransfer γ H Z r t := by
  apply ContinuousLinearMap.ext
  intro p
  rw [passiveTransfer_apply, passiveTransfer_apply]
  have hu := passiveColumn_solves β h z r p 0 t
  rw [funext hc] at hu
  have hout := hu.unique (passiveColumn_solves γ H Z r p 0 t)
    (continuous_along γ H Z).continuousOn (by simp) (by simp) t Set.right_mem_uIcc
  exact Prod.ext hout.1 hout.2

/-- Extending the periodic orbit by zero modes preserves the transfer
at every spectator frequency. -/
theorem passiveTransfer_lift {κ : Type*} [Fintype κ] (j : ι ↪ κ)
    {h : ι → ℝ} {H : κ → ℝ} (hh : ∀ i, H (j i) = h i)
    (β : ℝ) (z : State ι) (r t : ℝ) :
    passiveTransfer β H (liftState j z) r t = passiveTransfer β h z r t := by
  apply passiveTransfer_congr
  intro s
  rw [flow_lift j hh, coeff_liftState]

/-- A common frequency dilation changes the clock in the passive equation
by exactly the same factor as in the active equations. -/
theorem passiveTransfer_dilate (β a : ℝ) (h : ι → ℝ) (z : State ι) (r t : ℝ) :
    passiveTransfer β (a • h) z (a * r) t = passiveTransfer β h z r (a * t) := by
  apply ContinuousLinearMap.ext
  intro p
  rw [passiveTransfer_apply, passiveTransfer_apply]
  have hu : Passive.Solves (a*r) (fun s => coeff β (flow β (a • h) z s))
      (fun s => (passiveColumn β h z r p (a*s)).1)
      (fun s => (passiveColumn β h z r p (a*s)).2) 0 t := by
    intro s _
    have hd := passiveColumn_solves β h z r p 0 (a*s) (a*s) Set.right_mem_uIcc
    dsimp only at hd ⊢
    rw [flow_dilate]
    have ds := (hasDerivAt_id' s).const_mul a
    constructor
    · apply (hd.1.comp s ds).congr_deriv
      ring
    · apply (hd.2.comp s ds).congr_deriv
      ring
  have he := (passiveColumn_solves β (a • h) z (a*r) p 0 t).unique hu
    (continuous_along β (a • h) z).continuousOn (by simp) (by simp) t Set.right_mem_uIcc
  exact Prod.ext he.1 he.2

theorem passiveTransfer_dilate_period (β : ℝ) {a : ℝ} (ha : a ≠ 0)
    (h : ι → ℝ) (z : State ι) (r t : ℝ) :
    passiveTransfer β (a • h) z (a * r) (t / a) = passiveTransfer β h z r t := by
  rw [passiveTransfer_dilate, mul_div_cancel₀ _ ha]

end Kirchhoff.Modal
