module

public import Kirchhoff.Cascade.FarTransfer
public import Kirchhoff.Cascade.TrialBand
public import Kirchhoff.Cascade.MatchedTable
public import Kirchhoff.Cascade.TrialArc

@[expose] public section

/-!
# The passive part of the finite matching problem

The coefficient on a trial step is computed from its own input, including
both terminal offsets. The step on a propagated pair uses this coefficient,
even when that pair differs from the corresponding pair of the input table.
The selected line and the two far estimates use this same chronological
list of matrices.
-/

noncomputable section

namespace Kirchhoff.Cascade

set_option linter.concreteInstances false

open Trial Set Filter
open Gluing (Pair)

variable {N J K S : ℕ} {w : ℕ → ℕ} {β E a α κ L U l u M G ν : ℝ}
  {Ω : Label → ℝ} {x : Table N w Pair} {time : Table N w Pair → Node N w → ℝ}
  {ω : Mode N → ℝ} {σ : ℕ → ℝ} {d : Data N w Pair}

/-- The Wronskian gives the normalization used to choose the boundary
line. Outside the list of physical steps the transfer is the identity. -/
theorem Trial.trialTransfer_det (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair) (k : ℕ) (i : Mode N) :
    (trialTransfer β E ω σ time x k i).toContinuousLinearMap.det = 1 := by
  by_cases hk : k < offset w (4*N)
  · obtain ⟨s,t,st,rfl⟩ := step_at (N := N) (w := w) hk
    rw [trialTransfer_step β E ω σ time x st i]
    exact Gluing.det_transfer _ _ _ _ _
  · rw [trialTransfer, outgoing, dite_eq_right hk]
    change LinearMap.det (1 : Pair →ₗ[ℝ] Pair) = 1
    exact map_one _

namespace Far

/-- Coefficient offset for one trial table. -/
abbrev base (β : ℝ) (x : Table N w Pair) :=
  β - Data.terminal (ContinuousLinearMap.fst ℝ ℝ ℝ) x

def trialArcs (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair) (k : ℕ) :
    Arc (Mode N) :=
  outgoing ⟨0, 0, 0⟩ (fun s => ⟨rates ω σ s, inputState β E x s, time x s⟩) k

theorem trialArcs_step (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair)
    {s t : Node N w} (st : Step s t) :
    trialArcs β E ω σ time x (stamp s) = ⟨rates ω σ s, inputState β E x s, time x s⟩ := by
  rw [trialArcs, st.outgoing_eq]

theorem trialArcs_action (β E : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair)
    (k : ℕ) (hk : k < offset w (4*N)) (i : Mode N) :
    trialTransfer β E ω σ time x k i = (trialArcs β E ω σ time x k).action (base β x) i := by
  obtain ⟨s,t,st,rfl⟩ := step_at (N := N) (w := w) hk
  rw [trialTransfer_step β E ω σ time x st i, trialArcs_step β E ω σ time x st]
  rfl

theorem trialArcs_scaled (β E a : ℝ) (had : Frequencies.Admissible S Ω)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair) :
    Scaled S Ω a w (trialArcs β E (fun i => freq (had.embedding i.val))
      (fun j => S * a^j) time x) := by
  intro s t st i
  rw [trialArcs_step _ _ _ _ _ _ st]
  dsimp only [rates, Frequencies.ρ]
  rw [had.freq_embedding]

theorem inputState_eq (β E : ℝ) (hx : x ∈ d.box)
    {s t : Node N w} (hst : stamp s = stamp t) :
    inputState β E x s = inputState β E x t := by
  unfold inputState
  rw [← markedAt_stamp s, ← markedAt_stamp t, ← Data.descend_eq hx s, ← Data.descend_eq hx t, hst]

/-- Estimate the end of the step against the trial target. At a join both
copies have the same restored state because only the stored coordinates
and the omitted label enter the reconstruction. -/
def JumpBound (β E G κ : ℝ) (J : ℕ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair) : Prop :=
  ∀ s t, Step s t →
    |Modal.coeff (base β x) (localArc β E ω σ x s (time x s)) -
      Modal.coeff (base β x) (inputState β E x t)| ≤ G * δ κ J (gen s)

theorem JumpBound.successive (h : JumpBound β E G κ J ω σ time x) (hx : x ∈ d.box)
    (k : ℕ) (hk : k+1 < offset w (4*N)) :
    let A := trialArcs β E ω σ time x
    |(A (k+1)).coeffAt (base β x) 0 - (A k).coeffAt (base β x) (A k).T| ≤
      G * δ κ J (outgoing 0 (edge : Node N w → ℕ) k / 4) := by
  obtain ⟨s,t,st,rfl⟩ := step_at (N := N) (w := w) (show k < offset w (4*N) by omega)
  obtain ⟨p,q,pq,hp⟩ := step_at (N := N) (w := w) hk
  dsimp only
  rw [← hp, trialArcs_step _ _ _ _ _ _ pq, trialArcs_step _ _ _ _ _ _ st, st.outgoing_eq,
    Arc.coeffAt, Modal.flow_zero, abs_sub_comm]
  dsimp only
  rw [inputState_eq β E hx (hp.trans st.stamp_eq.symm)]
  exact h s t st

variable {A : ℝ} {y : Table N w Pair}

theorem trialArcs_bounds [Growth] (hx : x ∈ d.box) (hh : 0 ≤ l)
    (hw : ∀ m, (length w m : ℝ) ≤ 11 * H J (m/4))
    (hst : ∀ s t, Step s t → StepControl β E l u ω σ x y s t (time x s))
    (hshort : ∀ s t, Step s t → TrialArc.Control β E A u ω σ x s)
    (hjump : JumpBound β E G κ J ω σ time x) :
    ArcBounds N w J (β/2) β (ShortArcs.ceiling β E) A u (base β x) 11 G κ
      (trialArcs β E ω σ time x) := by
  refine ⟨?_, fun m _ => hw m, hjump.successive hx⟩
  intro k hk
  obtain ⟨s,t,st,rfl⟩ := step_at (N := N) (w := w) hk
  rw [trialArcs_step _ _ _ _ _ _ st]
  have h := hshort s t st
  have ht := (hst s t st).duration
  exact ⟨hh.trans ht.1, ht.2, h.hb, h.hbβ, h.hρ, h.he, (activeModes s)ᶜ, h.hH, h.hw⟩

/-- Parameters shared by all truncations. Only the last threshold, on
`J`, involves the band cost `M` and the single-jump coefficient `G`. -/
structure Uniform [Growth] (β E A u a α κ L U G M : ℝ) (K J : ℕ) : Prop where
  βpos : 0 < β
  growth : 1 < a
  lower : 0 < L
  upper : 0 < U
  alpha : 0 < α
  kappa : 0 < κ
  jump : 0 ≤ G
  cost : 0 < M
  large : 3 ≤ J
  width : WidthBounds (β/2) β (ShortArcs.ceiling β E) A u 11 G κ α a
    (Frequencies.scaleBound L U) (2*M) K J

theorem eventually_uniform [Growth] [Speed a] (E A : ℝ) (hβ : 0 < β) (hu : 0 < u) (ha : 1 < a)
    (hα : 0 < α) (hκ : 0 < κ) (hk : κ = Real.log a / 3) (hL : 0 < L) (hU : 0 < U) :
    ∀ᶠ K : ℕ in atTop, ∀ G : ℝ, 0 ≤ G → ∀ M : ℝ, 0 < M →
      ∀ᶠ J : ℕ in atTop, Uniform β E A u a α κ L U G M K J := by
  filter_upwards [eventually_widthBounds (β/2) β (ShortArcs.ceiling β E) A hu
    (show (0:ℝ) < 11 by norm_num) hκ hk hα ha (Frequencies.scaleBound_pos hL U)] with K hK
  intro G hG M hM
  filter_upwards [hK G hG (2*M) (by positivity), eventually_ge_atTop 3] with J hJ hj
  exact ⟨hβ, ha, hL, hU, hα, hκ, hG, hM, hj, hJ⟩

/-- The coefficient in the slow constraints is fixed before either band
width or initial index. -/
def slow (β E A u U : ℝ) :=
  Arc.slowConstant (β/2) β (ShortArcs.ceiling β E) A u (3*U/2)

theorem slow_pos (β E A : ℝ) (hu : 0 < u) (U : ℝ) : 0 < slow β E A u U := by
  have := Arc.control_pos (β/2) β (ShortArcs.ceiling β E) A
  unfold slow Arc.slowConstant
  positivity

/-- The concrete reference table and waiting counts at a given truncation. -/
structure Setup [Growth] (β E A u a α κ L U : ℝ) (S J : ℕ) (Ω : Label → ℝ)
    (d : Data N w Pair) : Prop where
  rounded : Frequencies.Admissible S Ω
  lower : ∀ i, L * a ^ i.1 ≤ Ω i
  upper : ∀ i, Ω i ≤ U * a ^ i.1
  waits : ∀ m, H J (m/4) ≤ (w m : ℝ)
  steps : ∀ m, (length w m : ℝ) ≤ 11 * H J (m/4)
  delta : d.δ = δ κ J
  alpha : d.α = α
  radii : d.R = R α J
  rates : d.ρ = Frequencies.ρ S Ω a
  slow_le : slow β E A u U ≤ d.C
  endpoints : d.EndpointBounds

theorem Setup.nonempty [Growth] (p : Setup β E A u a α κ L U S J Ω d)
    (ha : 0 < a) (hu : 0 < u) : d.box.Nonempty := by
  apply d.box_nonempty _ _ ((slow_pos β E A hu U).le.trans p.slow_le) _ p.endpoints
  · rw [p.delta]
    exact fun _ => (Real.exp_pos _).le
  · rw [p.radii]
    exact fun _ => (Real.exp_pos _).le
  · rw [p.rates]
    exact fun j i => (p.rounded.rho_pos ha j i).le

/-- The two estimates available once the selected band equations have been
solved for a trial. The line is allowed to depend on that trial. -/
def Boundary (K : ℕ) (M : ℝ) (T : ℕ → Mode N → Transfer)
    (y : Table N w Pair) : Prop :=
  ∃ e : Node N w → Mode N → Directions.Plane, (∀ s i, ‖e s i‖ = 1) ∧
    Selected K T e y ∧ BandCost K T e M

/-- Local estimates on a single input of the matching map. -/
structure TrialBounds (β E A l u G M κ : ℝ) (K J : ℕ)
    (ω : Mode N → ℝ) (σ : ℕ → ℝ) (d : Data N w Pair)
    (time : Table N w Pair → Node N w → ℝ) (x y : Table N w Pair) : Prop where
  active : ActiveBounds d y
  boundary : Boundary K M (trialTransfer β E ω σ time x) y
  step : ∀ s t, Step s t → StepControl β E l u ω σ x y s t (time x s)
  short : ∀ s t, Step s t → TrialArc.Control β E A u ω σ x s
  jump : JumpBound β E G κ J ω σ time x

/-- Passive self-mapping for every trial table. All indices in the
boundaries and in the outgoing steps refer to the same list of transfers. -/
theorem Uniform.propagationBounds [Growth] (h : Uniform β E A u a α κ L U G M K J)
    (p : Setup β E A u a α κ L U S J Ω d) (hl : 0 ≤ l) (hx : x ∈ d.box)
    (ht : TrialBounds β E A l u G M κ K J
      (fun i => freq (p.rounded.embedding i.val)) (fun j => S * a^j) d time x y) :
    PropagationBounds d y (trialTransfer β E (fun i => freq (p.rounded.embedding i.val))
      (fun j => S * a^j) time x) := by
  have harcs := trialArcs_bounds hx hl p.steps ht.step ht.short ht.jump
  refine h.width.propagationBounds (half_pos h.βpos) (by norm_num) h.jump h.growth
    h.lower h.upper p.rounded (trialArcs_scaled β E a p.rounded time x)
    harcs p.lower p.upper p.radii p.rates p.slow_le (trialArcs_action β E _ _ time x) ?_
  obtain ⟨e, he, hs, hb⟩ := ht.boundary
  have hnear := nearBand h.large h.kappa.le (show 0 ≤ d.α by rw [p.alpha]; exact h.alpha.le) h.cost.le
    p.delta p.waits p.endpoints ht.active (trialTransfer_det β E _ _ time x) he hs hb
  rw [p.alpha] at hnear
  exact hnear

/-- A matched table at a positive truncation, obtained from local estimates
on the trial box. No continuity of the chosen active corrections as auxiliary
objects or of a family of fixed points is needed. -/
theorem Uniform.exists_fits [Growth] (h : Uniform β E A u a α κ L U G M K J)
    (p : Setup β E A u a α κ L U S J Ω d) (hl : 0 ≤ l) (hu : 0 < u) (hN : 0 < N)
    {c : Table N w Pair → Table N w Pair}
    (ht : ∀ s t, Step s t → ContinuousOn (fun x => time x s) d.box)
    (hc : ContinuousOn c d.box)
    (hb : ∀ x ∈ d.box, TrialBounds β E A l u G M κ K J
      (fun i => freq (p.rounded.embedding i.val)) (fun j => S * a^j) d time x (c x)) :
    ∃ z : ArcTable N w, z.Fits p.rounded.embedding S a α J l u β E :=
  ArcTable.exists_fits hN (p.nonempty (zero_lt_one.trans h.growth) hu) p.radii ht hc
    (fun x hx => (hb x hx).active)
    (fun x hx => h.propagationBounds p hl hx (hb x hx))
    (fun x hx => (hb x hx).step)

end Far
end Kirchhoff.Cascade
