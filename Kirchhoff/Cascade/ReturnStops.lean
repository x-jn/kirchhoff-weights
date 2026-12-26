module

public import Kirchhoff.Cascade.ReturnResidual
public import Kirchhoff.Cascade.TrialFlight
public import Kirchhoff.Cascade.TrialMargin

@[expose] public section

/-!
# Stopped arcs from a frozen trial

All constants below are independent of the number of modes outside the
active set. A fixed branch on a finite profile can be used at every
truncation. The active estimates include the change of stopping time. Each
passive transfer is compared along that same arc and at that same time.
-/

noncomputable section

namespace Kirchhoff.Cascade.ReturnResidual

open Set Filter Modal Modal.Mark ShortArcs Trial TrialArc
open scoped Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Read a physical trajectory in the fixed ordering of the section. -/
def reorder (e : ι ≃ κ) (z : State κ) : State ι := (z.1 ∘ e, z.2 ∘ e)

theorem coeff_reorder (e : ι ≃ κ) (β : ℝ) (z : State κ) :
    Modal.coeff β (reorder e z) = Modal.coeff β z := by
  exact congrArg (β + ·) (Equiv.sum_comp e fun i => z.1 i ^ 2)

theorem flow_reorder (e : ι ≃ κ) (β : ℝ) {h : κ → ℝ} {η : ι → ℝ}
    (hh : ∀ i, h (e i) = η i) (z : State κ) (t : ℝ) :
    reorder e (flow β h z t) = flow β η (reorder e z) t := by
  refine congrFun (flow_unique (u := fun s => reorder e (flow β h z s)) (by simp) ?_) t
  intro s
  obtain ⟨hx,hv⟩ := hasDerivAt_field_iff.mp (hasDerivAt_flow β h z s)
  apply hasDerivAt_field_iff.mpr
  constructor
  · intro i
    rw [← hh i]
    exact hx (e i)
  · intro i
    rw [← hh i, coeff_reorder]
    exact hv (e i)

/-- The passive transfer in the trial schedule is exactly the same
operator as the continuous linear map used for the Taylor estimate. -/
theorem transfer_eq (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι) (t : ℝ) :
    (Gluing.transferEquiv β h z i t).toContinuousLinearMap =
      passiveTransfer β h z (h i) t := by
  ext <;> simp [Gluing.transferEquiv_apply, Gluing.transfer, Gluing.Frame.push,
    passiveTransfer]

variable {N : ℕ} {w : ℕ → ℕ} {s t : Node N w}
variable {x : Table N w Pair} {ω : Mode N → ℝ} {σ : ℕ → ℝ}
variable {D H ν v E β m r ε : ℝ}

/-- The matrix is valid at all times, whether or not they are crossing times. -/
def trialMatrix (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (x : Table N w Pair) (s : Node N w) (i : Mode N) (τ : ℝ) : Transfer :=
  passiveTransfer (β - B x) (rates ω σ s) (inputState β E x s) (rates ω σ s i) τ

theorem trialMatrix_eq (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair)
    (hs : Step s t) (i : Mode N) :
    (trialTransfer β E ω σ time x (stamp s) i).toContinuousLinearMap =
      trialMatrix β E ω σ x s i (time x s) := by
  rw [trialTransfer_step β E ω σ time x hs, transfer_eq]
  rfl

theorem trialMatrix_apply (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (x : Table N w Pair) (s : Node N w) {i : Mode N} (hi : i ≠ markMode s) (τ : ℝ) :
    trialMatrix β E ω σ x s i τ (x s i) = Gluing.slot (localArc β E ω σ x s τ) i := by
  have h := passiveTransfer_flow (β - B x) (rates ω σ s) (inputState β E x s) i τ
  have h₀ : ((inputState β E x s).1 i, (inputState β E x s).2 i) = x s i :=
    Gluing.slot_restore β E (B x) (G x) (x s) hi
  rw [h₀] at h
  exact h

variable [DecidableEq ι] {o k : ι} {q : Coords o} {a : Parameters ι}
    {e : ι ≃ ↥(activeModes s)}

/-- Agreement of a physical trial with a section in fixed coordinates. -/
structure Realizes (e : ι ≃ ↥(activeModes s)) (x : Table N w Pair) (q : Coords o) : Prop where
  mark : e o = activeMark s
  chart : (fun i => x s (e i).val) = pad o q

omit [Fintype ι] in
theorem Realizes.kept (h : Realizes e x q) (i : Axis o) :
    x s (e i.val).val = q i :=
  (congrFun h.chart i.val).trans (pad_apply o q i)

omit [Fintype ι] in
theorem Realizes.ne (h : Realizes e x q) (i : Axis o) :
    (e i.val).val ≠ markMode s := by
  rw [← activeMark_val, ← h.mark]
  exact Subtype.val_injective.ne (e.injective.ne i.property)

theorem realizes_profile {d : Data N w Pair} (hx : x ∈ d.box) (o : ι) (i : Axis o)
    (h : Fintype.card (Axis o) = slotCount (edge s)) :
    Realizes (profileEquiv s o i h) x
      (ActiveSlots.extract (profileSlot s i h) (x s)) := by
  refine ⟨profileEquiv_omitted .., ?_⟩
  funext j
  by_cases hj : j = o
  · subst j
    simp [pad, d.omitted_zero hx s (markMode s) (markMode_val s)]
  · let j' : Axis o := ⟨j,hj⟩
    change x s (profileEquiv s o i h j'.val).val = pad o _ j'.val
    rw [profileEquiv_kept, pad_apply, ActiveSlots.extract_apply]

theorem Realizes.initial (h : Realizes e x q) (a : Parameters ι) :
    reorder e (restore a.1.1 a.1.2 0 0 (activeMark s) (fun i => x s i.val)) =
      start (a, q) := by
  rw [← h.mark]
  exact (restore_equiv e a.1.1 a.1.2 0 0 o (fun i => x s i.val)).trans
    (congrArg (restore a.1.1 a.1.2 0 0 o) h.chart)

theorem Realizes.margin (h : Realizes e x q) (a : Parameters ι) :
    Mark.margin a.1.1 a.1.2 0 0 (activeMark s) (fun i => x s i.val) =
      inputRad (o := o) (a, q) := by
  rw [← h.mark]
  exact (margin_equiv e a.1.1 a.1.2 0 0 o (fun i => x s i.val)).trans
    (congrArg (Mark.margin a.1.1 a.1.2 0 0 o) h.chart)

theorem Realizes.ideal_eq (h : Realizes e x q) (a : Parameters ι) (τ : ℝ) :
    reorder e (ideal a.1.1 a.1.2 x s (a.2 ∘ e.symm) τ) = arc (a, q) τ := by
  unfold ideal
  rw [flow_reorder e a.1.1 (η := a.2) (by simp), h.initial a]
  rfl

theorem Realizes.coeff_eq (h : Realizes e x q) (a : Parameters ι) (τ : ℝ) :
    Modal.coeff a.1.1 (ideal a.1.1 a.1.2 x s (a.2 ∘ e.symm) τ) =
      Modal.coeff a.1.1 (arc (a, q) τ) := by
  rw [← coeff_reorder e, h.ideal_eq a]

/-- Error factor for comparison at a fixed time. -/
def activeCost (β E H D m : ℝ) : ℝ :=
  tubeFactor β E H D m

/-- Error factor for the active state at the chosen crossing. -/
def hitCost (β E H D m ν v : ℝ) : ℝ :=
  hitFactor β E H D m ν v

/-- A single comparison scale for the coefficient, frequency and time
in the passive equation. -/
def passiveCost (β E H D m ν v : ℝ) : ℝ :=
  max 1 (max (6 * (ceiling β E + 2) * activeCost β E H D m + 1)
    (activeCost β E H D m / (ν * (v / 2))))

/-- The passive matrix error factor. The frequency bound U may be larger
than the bound H imposed on the active labels. -/
def matrixCost (β E H D m ν v U : ℝ) : ℝ :=
  sensitivity U (β + ceiling β E + 1) D * passiveCost β E H D m ν v

variable {b : Branch o k} {τ : ℝ}

/-- A crossing produced by comparison with a fixed ideal branch.
In particular the ideal phase space need not depend on the truncation. -/
structure Stopped (b : Branch o k) (a : Parameters ι) (q : Coords o)
    (e : ι ≃ ↥(activeModes s)) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (x : Table N w Pair) (D H m ν r ε τ : ℝ) : Prop where
  safe : Safe b (a, q) D m r
  real : Realizes e x q
  estimates : Estimates a.1.1 a.1.2 H m D ν ε ω σ x s (a.2 ∘ e.symm)
  radius : 0 ≤ r
  time : τ ∈ Ioo (b.time (a, q) - r) (b.time (a, q) + r)
  zero : (localArc a.1.1 a.1.2 ω σ x s τ).1 (e k).val = 0
  velocity : b.speed / 2 ≤ (localArc a.1.1 a.1.2 ω σ x s τ).2 (e k).val
  change : |τ - b.time (a, q)| ≤ activeCost a.1.1 a.1.2 H D m * ε / (ν * (b.speed / 2))
  active : ‖ShortArcs.restrict (activeModes s) (localArc a.1.1 a.1.2 ω σ x s τ) -
      ideal a.1.1 a.1.2 x s (a.2 ∘ e.symm) (b.time (a, q))‖ ≤
      hitCost a.1.1 a.1.2 H D m ν b.speed * ε
  coefficient : ∀ u ∈ Icc 0 D, |Modal.coeff (a.1.1 - B x) (localArc a.1.1 a.1.2 ω σ x s u) -
      Modal.coeff a.1.1 (arc (a, q) u)| ≤
      (6 * (ceiling a.1.1 a.1.2 + 2) * activeCost a.1.1 a.1.2 H D m + 1) * ε
  unique : ∀ u ∈ Icc (b.time (a, q) - r) (b.time (a, q) + r),
    (localArc a.1.1 a.1.2 ω σ x s u).1 (e k).val = 0 → u = τ

/-- Existence and uniqueness use just the frozen scalar estimates and
the ideal branch with its positive velocity. -/
theorem stop (hs : Safe b (a,q) D m r) (h : Realizes e x q)
    (he : Estimates a.1.1 a.1.2 H m D ν ε ω σ x s (a.2 ∘ e.symm)) (hr : 0 ≤ r)
    (hc : activeCost a.1.1 a.1.2 H D m * ε ≤ b.speed / 2)
    (ht : activeCost a.1.1 a.1.2 H D m * ε < ν * (b.speed / 2) * r) :
    ∃ τ, Stopped b a q e ω σ x D H m ν r ε τ := by
  have hg : (ideal a.1.1 a.1.2 x s (a.2 ∘ e.symm) (b.time (a, q))).1 (e k) = 0 := by
    change (reorder e _).1 k = 0
    rw [h.ideal_eq a]
    exact b.height_zero hs.source
  have hv : ∀ u ∈ Icc (b.time (a, q) - r) (b.time (a, q) + r),
      b.speed ≤ (ideal a.1.1 a.1.2 x s (a.2 ∘ e.symm) u).2 (e k) := by
    intro u hu
    change b.speed ≤ (reorder e _).2 k
    rw [h.ideal_eq a]
    exact (b.speed_lt _ hs.source u (hs.window hu)).le
  obtain ⟨_, τ, hτ, hz, hv', hdiff, hactive, _, hcoeff, hu⟩ :=
    he.stop (e k) b.speed_pos hr hs.duration hc ht hg hv
  refine ⟨τ, hs, h, he, hr, hτ, hz, hv', hdiff, hactive, ?_, hu⟩
  intro u hv
  rw [← h.coeff_eq a]
  exact hcoeff u hv

/-- A smaller common window has a positive lower time bound, as required
when assembling arcs in physical time. -/
theorem flight_window {l v R : ℝ} (hs : Safe b (a,q) D m r) (h : Realizes e x q)
    (hst : Step s t) (hk : e k = hst.targetMark) (hl : l ≤ r - R) (hR : R ≤ r)
    (hv : v ≤ b.speed) :
    Window a.1.1 a.1.2 l D v R x hst (a.2 ∘ e.symm) (b.time (a,q)) := by
  have hsub : Icc (b.time (a,q) - R) (b.time (a,q) + R) ⊆
      Icc (b.time (a,q) - r) (b.time (a,q) + r) :=
    Icc_subset_Icc (sub_le_sub_left hR _) (add_le_add_right hR _)
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    exact ⟨by linarith [hu.1, (hs.duration (hsub hu)).1,
      (hs.duration (show b.time (a,q) - r ∈ Icc (b.time (a,q) - r) (b.time (a,q) + r) from
        ⟨le_rfl,by linarith [hu.1,hu.2]⟩)).1], (hs.duration (hsub hu)).2⟩
  · rw [← hk]
    change (reorder e _).1 k = 0
    rw [h.ideal_eq a]
    exact b.height_zero hs.source
  · intro u hu
    rw [← hk]
    change v ≤ (reorder e _).2 k
    rw [h.ideal_eq a]
    exact hv.trans (b.speed_lt _ hs.source u (hs.window (hsub hu))).le

/-- Any continuous choice of the crossing in the smaller window has
the same estimates as the one obtained directly from comparison. -/
theorem stopped_of_flight {l u v R : ℝ} (hs : Safe b (a,q) D m r)
    (h : Realizes e x q) (he : Estimates a.1.1 a.1.2 H m D ν ε ω σ x s (a.2 ∘ e.symm))
    (hk : (e k).val = markMode t)
    (hf : Flight a.1.1 a.1.2 H D m ν v R ε l u ω σ x s t
      (a.2 ∘ e.symm) (b.time (a,q)) τ)
    (hR : 0 ≤ R) (hR' : R ≤ r) (hv : v ≤ b.speed)
    (hc : tubeFactor a.1.1 a.1.2 H D m * ε ≤ v / 2)
    (ht : tubeFactor a.1.1 a.1.2 H D m * ε < ν * (v / 2) * R) :
    Stopped b a q e ω σ x D H m ν r ε τ := by
  have hv' : v / 2 ≤ b.speed / 2 := by linarith
  obtain ⟨d, hd⟩ := stop hs h he (hR.trans hR') (hc.trans hv')
    (ht.trans_le (mul_le_mul (mul_le_mul_of_nonneg_left hv' he.hν.le) hR' hR
      (mul_nonneg he.hν.le (half_pos b.speed_pos).le)))
  have hτ : τ = d := hd.unique τ (by
    constructor <;> linarith [hf.window.1, hf.window.2]) (by rw [hk]; exact hf.zero)
  exact hτ.symm ▸ hd

namespace Stopped

variable (h : Stopped b a q e ω σ x D H m ν r ε τ)
include h

theorem duration : τ ∈ Icc 0 D := h.safe.duration (Ioo_subset_Icc_self h.time)

theorem duration_ideal : b.time (a,q) ∈ Icc 0 D :=
  h.safe.duration ⟨sub_le_self _ h.radius, le_add_of_nonneg_right h.radius⟩

theorem error_nonneg : 0 ≤ ε := (abs_nonneg _).trans h.estimates.hx

theorem trial_bound (u : ℝ) :
    |Modal.coeff (a.1.1 - B x) (localArc a.1.1 a.1.2 ω σ x s u)| ≤
      a.1.1 + ceiling a.1.1 a.1.2 + 1 := by
  have h₀ := h.estimates
  have hb := sub_nonneg.mpr h₀.hb
  have he : energy (a.1.1 - B x) (localArc a.1.1 a.1.2 ω σ x s u) ≤
      ceiling a.1.1 a.1.2 := by
    rw [localArc, energy_flow]
    exact restored_energy_le h₀.hB h₀.hb h₀.hG h₀.positive.le
  rw [abs_of_nonneg (hb.trans (coeff_lower _ _))]
  exact (coeff_upper hb he).trans (by linarith [h₀.hB])

theorem ideal_bound (u : ℝ) :
    |Modal.coeff a.1.1 (arc (a, q) u)| ≤ a.1.1 + ceiling a.1.1 a.1.2 + 1 := by
  have hb := h.estimates.hB.trans h.estimates.hb
  rw [abs_of_nonneg (hb.trans (coeff_lower _ _))]
  exact coeff_upper hb ((arc_energy (b.valid h.safe.source) u).le.trans
    (show a.1.2 ≤ ceiling a.1.1 a.1.2 by unfold ceiling; linarith [sq_nonneg a.1.1]))

theorem active_pair (i : Axis k) :
    ‖Gluing.slot (localArc a.1.1 a.1.2 ω σ x s τ) (e i.val).val - b.flight a q i‖ ≤
      hitCost a.1.1 a.1.2 H D m ν b.speed * ε := by
  have hc := coords_le (ShortArcs.restrict (activeModes s)
    (localArc a.1.1 a.1.2 ω σ x s τ) -
    ideal a.1.1 a.1.2 x s (a.2 ∘ e.symm) (b.time (a,q))) (e i.val)
  change ‖_ - read k (arc (a,q) (b.time (a,q))) i‖ ≤ _
  rw [← h.real.ideal_eq a, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (max_le hc.1 hc.2).trans h.active

/-- Uniform operator estimate on a passive frequency. Both the input
and the output are evaluated at the same stopped trajectory. -/
theorem matrix {U r₀ : ℝ} (i : Mode N) (hi : |rates ω σ s i| ≤ U)
    (hi' : |r₀| ≤ U) (herr : |rates ω σ s i - r₀| ≤ ε) :
    ‖trialMatrix a.1.1 a.1.2 ω σ x s i τ -
      passiveTransfer a.1.1 a.2 (start (a,q)) r₀ (b.time (a,q))‖ ≤
      matrixCost a.1.1 a.1.2 H D m ν b.speed U * ε := by
  let L := passiveCost a.1.1 a.1.2 H D m ν b.speed
  have h₁ : 1 ≤ L := le_max_left ..
  have h₂ : 6 * (ceiling a.1.1 a.1.2 + 2) * activeCost a.1.1 a.1.2 H D m + 1 ≤ L :=
    le_max_of_le_right (le_max_left ..)
  have h₃ : activeCost a.1.1 a.1.2 H D m / (ν * (b.speed / 2)) ≤ L :=
    le_max_of_le_right (le_max_right ..)
  have htime : |τ - b.time (a,q)| ≤ L * ε := by
    refine h.change.trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right h₃ h.error_nonneg
  rw [matrixCost, mul_assoc]
  exact transfer_comparison hi hi' (herr.trans (le_mul_of_one_le_left h.error_nonneg h₁))
    (fun u _ => h.trial_bound u) (fun u _ => h.ideal_bound u)
    (fun u hu => (h.coefficient u hu).trans (mul_le_mul_of_nonneg_right h₂ h.error_nonneg))
    h.duration h.duration_ideal htime

end Stopped

/-- The ideal transfer from a retained input mode, with the same physical
duration as the entire selected branch. -/
def idealMatrix (b : Branch o k) (a : Parameters ι) (i : Axis o) (q : Coords o) : Transfer :=
  passiveTransfer a.1.1 a.2 (start (a, q)) (a.2 i.val) (b.time (a, q))

theorem Stopped.active_matrix (h : Stopped b a q e ω σ x D H m ν r ε τ)
    (i : Axis o) :
    ‖trialMatrix a.1.1 a.1.2 ω σ x s (e i.val).val τ - idealMatrix b a i q‖ ≤
      matrixCost a.1.1 a.1.2 H D m ν b.speed (H + 1) * ε := by
  have h₁ := h.estimates.hρ _ (e i.val).property
  have h₂ : |rates ω σ s (e i.val).val - a.2 i.val| ≤ ε := by
    simpa using h.estimates.hρη (e i.val)
  refine h.matrix _ (h₁.trans (le_add_of_nonneg_right zero_le_one)) ?_ h₂
  have h₃ := abs_sub_abs_le_abs_sub (a.2 i.val) (rates ω σ s (e i.val).val)
  rw [abs_sub_comm] at h₃
  linarith [h.estimates.hε]

open scoped ContDiff in
set_option maxHeartbeats 500000 in
/-- Smoothness on the branch domain includes the prescribed event time. -/
theorem contDiffAt_idealMatrix (hs : (a,q) ∈ b.source) (i : Axis o) :
    ContDiffAt ℝ ∞ (idealMatrix b a i) q := by
  have hp : ContDiffAt ℝ ∞ (fun y : Coords o => (a,y)) q :=
    (contDiffAt_const (c := a)).prodMk contDiffAt_id
  have hstart := (contDiffAt_start (b.valid hs)).comp q hp
  have htime := (b.contDiffAt_time hs).comp q hp
  have hj := (contDiff_passiveTransfer_joint (ι := ι)).contDiffAt.comp q
    ((((contDiffAt_const (c := (a.1.1, a.2))).prodMk hstart).prodMk
      (contDiffAt_const (c := a.2 i.val))).prodMk htime)
  exact hj

/-- Exact on every return, including at vanishing external amplitude. -/
theorem flight_matrix (b : Branch o o) (a : Parameters ι) (i : Axis o) (q : Coords o) :
    b.flight a q i = idealMatrix b a i q (q i) := by
  have he : ((start (a,q)).1 i.val, (start (a,q)).2 i.val) = q i :=
    congrFun (read_lift a.1.1 a.1.2 o q) i
  unfold idealMatrix
  rw [← he, passiveTransfer_flow]
  rfl


end Kirchhoff.Cascade.ReturnResidual
