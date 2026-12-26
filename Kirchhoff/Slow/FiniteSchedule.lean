module

public import Kirchhoff.Slow.Quarters
public import Kirchhoff.Slow.Stable
public import Kirchhoff.Dynamics.Hyperbolic

@[expose] public section

/-!
# A transverse two-sided orbit of the limiting slow maps

The finite switches are composed in a single middle block. Every high and
low duration remains explicit in its list. The homogeneous two-sided
variational equation is tested at the end of this block. On the left,
preservation of area with the decaying separatrix tangent forces any
bounded variation into its span. On the right, the stable graph identifies
all bounded variations. The finite-time transversality determinant then
excludes a nonzero bounded variation.
-/

noncomputable section

open Real Set Filter Topology
open scoped ContDiff

namespace Kirchhoff.Slow.Pendulum

/-- The first component of each time pair is the high duration. -/
def schedule (α L β H : ℝ) : List (ℝ × ℝ) → (ℝ × ℝ) → ℝ × ℝ
  | [] => id
  | (a, b) :: p => schedule α L β H p ∘ flow α L b ∘ flow β H a

/-- One low unit before the switches, a finite middle, or the entire
high-low period after the switches. -/
def block (α L β H : ℝ) (p : List (ℝ × ℝ)) (k : ℤ) : ℝ × ℝ → ℝ × ℝ :=
  if k < 0 then flow α L 1 else if k = 0 then schedule α L β H p else cycle α L β H

/-- The first switch is at k=0, the right-tail starting mark at k=1. -/
def orbit (α L β H : ℝ) (p : List (ℝ × ℝ)) (k : ℤ) : ℝ × ℝ :=
  if k ≤ 0 then flow α L k (0, L)
  else (cycle α L β H)^[k.toNat - 1] (schedule α L β H p (0, L))

/-- Derivatives along the actual limiting orbit. -/
def linear (α L β H : ℝ) (p : List (ℝ × ℝ)) (k : ℤ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  fderiv ℝ (block α L β H p k) (orbit α L β H p k)

/-- The data for the two-sided limiting difference equation. The
existence theorem below takes only the four scalar inequalities. -/
structure Connection (α L β H : ℝ) (p : List (ℝ × ℝ)) : Prop where
  nonempty : p ≠ []
  positive : ∀ t ∈ p, 0 < t.1 ∧ 0 < t.2
  step : ∀ k, orbit α L β H p (k + 1) = block α L β H p k (orbit α L β H p k)
  left_limit : Tendsto (orbit α L β H p) atBot (𝓝 left)
  right_limit : Tendsto (orbit α L β H p) atTop (𝓝 0)
  left_deriv : Tendsto (linear α L β H p) atBot (𝓝 (fderiv ℝ (flow α L 1) left))
  right_deriv : Tendsto (linear α L β H p) atTop (𝓝 (fderiv ℝ (cycle α L β H) 0))
  kernel : Kirchhoff.Hyperbolic.TrivialKernel (fun k x => linear α L β H p k x)

variable {α L β H : ℝ} {p : List (ℝ × ℝ)}

theorem schedule_smooth (α L β H : ℝ) (p : List (ℝ × ℝ)) :
    ContDiff ℝ ∞ (schedule α L β H p) := by
  induction p with
  | nil => exact contDiff_id
  | cons t p ih =>
    obtain ⟨a,b⟩ := t
    rw [schedule]
    exact ih.comp ((contDiff_flow α L b).comp (contDiff_flow β H a))

theorem block_smooth (α L β H : ℝ) (p : List (ℝ × ℝ)) (k : ℤ) :
    ContDiff ℝ ∞ (block α L β H p k) := by
  unfold block
  split
  · exact contDiff_flow _ _ _
  · split
    · exact schedule_smooth _ _ _ _ _
    · exact contDiff_cycle _ _ _ _


/-! ## The derivative of the prescribed composition -/

/-- Lift a time map to position and variation. -/
def jetMap (f : ℝ × ℝ → ℝ × ℝ) (x : State) : State :=
  (f x.1, fderiv ℝ f x.1 x.2)

theorem jetMap_comp {f g : ℝ × ℝ → ℝ × ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : State) :
    jetMap (f ∘ g) x = jetMap f (jetMap g x) := by
  unfold jetMap
  rw [fderiv_comp _ (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)]
  rfl

/-- An explicitly parametrized flight computes both the true map and
its fixed-time derivative, by uniqueness of the two equations. -/
theorem Flight.actual {τ : ℝ} {x y : State} (h : Flight α L τ x y) :
    jetMap (flow α L τ) x = y := by
  obtain ⟨_, u, s, U, S, hu, hv, rfl, rfl⟩ := h
  have he (t : ℝ) : flow α L t (u 0, s 0) = (u t, s t) := by
    simpa using hu.advance 0 t
  have hfirst : (fun t => (flow α L t (u 0, s 0)).1) = u := by
    ext t
    rw [he]
  have hw := flow_variation α L (u 0, s 0) (U 0, S 0)
  rw [hfirst] at hw
  have he' := hw.unique hv (t₀ := 0) (by simp) (by simp) τ
  exact Prod.ext (he τ) (Prod.ext he'.1 he'.2)

/-- The same conclusion for a whole finite schedule. -/
theorem Runs.actual {x y : State} (h : Runs α L β H p x y) :
    jetMap (schedule α L β H p) x = y := by
  induction h with
  | nil => simp [schedule, jetMap]
  | cons hi lo _ ih =>
    rw [schedule, jetMap_comp (schedule_smooth _ _ _ _ _)
      ((contDiff_flow _ _ _).comp (contDiff_flow _ _ _)),
      jetMap_comp (contDiff_flow _ _ _) (contDiff_flow _ _ _), hi.actual, lo.actual]
    exact ih

/-- A fixed-time derivative preserves the alternating form. -/
theorem area_flow (α L t : ℝ) (z : ℝ × ℝ) :
    Kirchhoff.Hyperbolic.Area (fderiv ℝ (flow α L t) z) := by
  intro v w
  have h := (flow_variation α L z v).area_eq (flow_variation α L z w) t 0
  simp only [fderiv_flow_zero, Prod.mk.eta] at h
  exact h


/-! ## The block recurrence and its limits -/

theorem orbit_zero (α L β H : ℝ) (p : List (ℝ × ℝ)) :
    orbit α L β H p 0 = (0,L) := by simp [orbit]

theorem orbit_one (α L β H : ℝ) (p : List (ℝ × ℝ)) :
    orbit α L β H p 1 = schedule α L β H p (0,L) := by simp [orbit]

theorem orbit_right (α L β H : ℝ) (p : List (ℝ × ℝ)) (n : ℕ) :
    orbit α L β H p (n + 1) =
      (cycle α L β H)^[n] (schedule α L β H p (0,L)) := by
  rw [orbit, ite_eq_right (by omega)]
  congr 2

theorem orbit_step (α L β H : ℝ) (p : List (ℝ × ℝ)) (k : ℤ) :
    orbit α L β H p (k+1) = block α L β H p k (orbit α L β H p k) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [block, ite_eq_left hk, orbit, ite_eq_left (by omega), orbit, ite_eq_left hk.le, Int.cast_add,
      Int.cast_one, flow_add]
  · simp [orbit_zero, orbit_one, block]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = n + 1 := ⟨k.toNat - 1, by omega⟩
    rw [block, ite_eq_right (not_lt.mpr hk.le), ite_eq_right hk.ne', hn, orbit_right,
      show (n : ℤ) + 1 + 1 = ((n + 1 : ℕ) : ℤ) + 1 by omega,
      orbit_right, Function.iterate_succ_apply']

theorem flow_crossing (α L t : ℝ) :
    flow α L t (0,L) = (sep α L t, L * cos (sep α L t)) := by
  simpa [sep_zero] using (sep_solves α L).advance 0 t

theorem orbit_left_limit (hα : 0 < α) (hL : 0 < L) (β H : ℝ) (p : List (ℝ × ℝ)) :
    Tendsto (orbit α L β H p) atBot (𝓝 left) := by
  have hi : Tendsto (fun k : ℤ => (k : ℝ)) atBot atBot :=
    tendsto_intCast_atBot_iff.mpr (tendsto_id : Tendsto id atBot (atBot : Filter ℤ))
  apply ((sep_limit hα hL).comp hi).congr'
  filter_upwards [eventually_le_atBot (0 : ℤ)] with k hk
  simp only [Function.comp_def, orbit, ite_eq_left hk, flow_crossing]

theorem orbit_right_limit
    (h : Tendsto (fun n : ℕ => (cycle α L β H)^[n] (schedule α L β H p (0,L)))
      atTop (𝓝 0)) : Tendsto (orbit α L β H p) atTop (𝓝 0) := by
  have hi : Tendsto (fun k : ℤ => k.toNat - 1) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop ((n : ℤ) + 1)] with k hk
    omega
  apply (h.comp hi).congr'
  filter_upwards [eventually_gt_atTop (0 : ℤ)] with k hk
  simp only [Function.comp_def, orbit, ite_eq_right hk.not_ge]

theorem linear_left_limit (h : Tendsto (orbit α L β H p) atBot (𝓝 left)) :
    Tendsto (linear α L β H p) atBot (𝓝 (fderiv ℝ (flow α L 1) left)) := by
  have hc := (contDiff_flow α L 1).continuous_fderiv (by simp)
  apply ((hc.tendsto left).comp h).congr'
  filter_upwards [eventually_lt_atBot (0 : ℤ)] with k hk
  simp only [Function.comp_def, linear, block, ite_eq_left hk]

theorem linear_right_limit (h : Tendsto (orbit α L β H p) atTop (𝓝 0)) :
    Tendsto (linear α L β H p) atTop (𝓝 (fderiv ℝ (cycle α L β H) 0)) := by
  have hc := (contDiff_cycle α L β H).continuous_fderiv (by simp)
  apply ((hc.tendsto 0).comp h).congr'
  filter_upwards [eventually_gt_atTop (0 : ℤ)] with k hk
  simp only [Function.comp_def, linear, block, ite_eq_right (not_lt.mpr hk.le), ite_eq_right hk.ne']


/-! ## The bounded-variation test -/

open Kirchhoff.Hyperbolic

theorem left_area {k : ℤ} (hk : k < 0) : Area (linear α L β H p k) := by
  rw [linear, block, ite_eq_left hk]
  exact area_flow _ _ _ _

theorem left_field_step {k : ℤ} (hk : k < 0) :
    field α L (orbit α L β H p (k+1)) =
      linear α L β H p k (field α L (orbit α L β H p k)) := by
  rw [orbit_step, linear, block, ite_eq_left hk]
  simpa using (fderiv_flow_field α L 1 (orbit α L β H p k) 1).symm

/-- A backward bounded variation on the left is forced to be
collinear with the separatrix tangent at the first switch. -/
theorem left_tangent (hα : 0 < α) (hL : 0 < L)
    {v : ℤ → Plane} {B : ℝ} (hb : ∀ k, ‖v k‖ ≤ B)
    (hv : ∀ k, k < 0 → v (k+1) = linear α L β H p k (v k)) :
    ∃ c : ℝ, v 0 = c • field α L (0,L) := by
  let u := fun k => field α L (orbit α L β H p k)
  have hu : Tendsto u atBot (𝓝 0) := by
    have hc : Continuous (field α L) := by unfold field; fun_prop
    have he : field α L left = 0 := by simp [field, left]
    simpa only [u, Function.comp_def, he] using (hc.tendsto left).comp (orbit_left_limit hα hL β H p)
  let a := fun k => wedge (u k) (v k)
  have hs (k : ℤ) (hk : k < 0) : a (k+1) = a k := by
    simp only [a, u, left_field_step hk, hv k hk]
    exact left_area hk _ _
  have ha (n : ℕ) : a (-(n : ℤ)) = a 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← hs _ (by omega), show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega, ih]
  have hae : ∀ᶠ k in atBot, a k = a 0 := by
    filter_upwards [eventually_le_atBot (0 : ℤ)] with k hk
    simpa only [show -((-k).toNat : ℤ) = k by omega] using ha (-k).toNat
  have hlim : Tendsto a atBot (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => 2 * ‖u k‖ * B) ?_ ?_
    · intro k
      rw [Real.norm_eq_abs]
      exact (wedge_le (u k) (v k)).trans
        (mul_le_mul_of_nonneg_left (hb k) (by positivity))
    · simpa using (hu.norm.const_mul 2).mul_const B
  have hz : a 0 = 0 := tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hae)
  simp only [a, u, orbit_zero] at hz
  exact wedge_eq_zero (by simp [field, hα.ne', hL.ne']) hz


/-- A zero variation at the first switch is zero throughout. For
negative times this uses injectivity of the time-one derivatives. -/
theorem variation_zero {v : ℤ → Plane}
    (hv : ∀ k, v (k+1) = linear α L β H p k (v k)) (h0 : v 0 = 0) : v = 0 := by
  funext k
  change v k = 0
  induction k using Int.induction_on with
  | zero => exact h0
  | succ n ih => rw [hv, ih, map_zero]
  | pred n ih =>
    apply (left_area (α := α) (L := L) (β := β) (H := H) (p := p)
      (k := -(n : ℤ) - 1) (by omega)).inj
    rw [← hv, sub_add_cancel, ih, map_zero]


/-- Shift the forward variational equation to a nonnegative index. -/
theorem right_tangent {G : ℝ → ℝ} {r : ℝ}
    (he : schedule α L β H p (0,L) = (G r,r)) (hs : Stable.OnStable (cycle α L β H) G r)
    {v : ℤ → Plane} {B : ℝ} (hb : ∀ k, ‖v k‖ ≤ B)
    (hv : ∀ k, 0 < k → v (k+1) = linear α L β H p k (v k)) :
    (v 1).1 = deriv G r * (v 1).2 := by
  let w : ℕ → Plane := fun n => v (n + 1)
  have hw (n : ℕ) :
      w (n+1) = fderiv ℝ (cycle α L β H) ((cycle α L β H)^[n] (G r,r)) (w n) := by
    unfold w
    rw [Nat.cast_add, Nat.cast_one, hv _ (by omega), linear, block, ite_eq_right (by omega),
      ite_eq_right (by omega), orbit_right, he]
  have h := (hs.bounded_iff w hw).mp ⟨B, fun n => hb (n+1)⟩
  simpa only [w, Nat.cast_zero, zero_add] using h

/-- The stable graph intersects the transported unstable line
transversely. Together with the half-line tests this implies that
the homogeneous bounded variational equation has zero kernel. -/
theorem kernel_of_transverse (hα : 0 < α) (hL : 0 < L) {G : ℝ → ℝ} {r : ℝ}
    (he : schedule α L β H p (0,L) = (G r,r)) (hs : Stable.OnStable (cycle α L β H) G r)
    (ht : Transverse G (G r,r) (fderiv ℝ (schedule α L β H p) (0,L) (field α L (0,L)))) :
    TrivialKernel (fun k x => linear α L β H p k x) := by
  rintro v ⟨B, hb⟩ hv
  obtain ⟨c, hc⟩ := left_tangent hα hL hb (fun k _ => hv k)
  have hright := right_tangent he hs hb (fun k _ => hv k)
  have hstep := hv 0
  simp only [zero_add, linear, block, lt_self_iff_false, ite_false, ite_true,
    orbit_zero, hc, map_smul] at hstep
  have hcz : c = 0 := by
    by_contra hn
    apply ht.smul hn
    rw [← hstep]
    exact sub_eq_zero.mpr hright
  exact variation_zero hv (by rw [hc, hcz, zero_smul])


/-! ## Actual stable graph and unconditional connection -/

/-- All sufficiently large finite lengths work. Both the curve and the
transported tangent are now obtained from the nonlinear flow. -/
theorem matched_schedules (hα : 0 < α) (hL : 0 < L) (hβ : 0 < β) (h : L < H) :
    ∃ G : ℝ → ℝ, G 0 = 0 ∧ HasDerivAt G 0 0 ∧ ContDiffAt ℝ 1 G 0 ∧
      ∀ᶠ n : ℕ in atTop, ∃ (p : List (ℝ × ℝ)) (r : ℝ),
        p.length = n + 1 ∧ (∀ t ∈ p, 0 < t.1 ∧ 0 < t.2) ∧ r ≠ 0 ∧
        schedule α L β H p (0,L) = (G r,r) ∧ Stable.OnStable (cycle α L β H) G r ∧
        Transverse G (G r,r) (fderiv ℝ (schedule α L β H p) (0,L) (field α L (0,L))) := by
  obtain ⟨hu, hs, hF, h0, hD⟩ := cycle_hyperbolic hα hL hβ h
  obtain ⟨G, hz, hd, hG, hW⟩ := Stable.exists_graph (cycle α L β H) hu hs hF h0 hD
  refine ⟨G, hz, hd, hG, ?_⟩
  filter_upwards [transverse_schedule hα hβ hL h hG hz hd.deriv
    (W := {r | Stable.OnStable (cycle α L β H) G r}) hW] with n hn
  obtain ⟨p, y, hlen, hrun, hw, hne, he, _, ht⟩ := hn
  have hp : schedule α L β H p (0,L) = y.1 := congrArg Prod.fst hrun.actual
  have hv : fderiv ℝ (schedule α L β H p) (0,L) (field α L (0,L)) = y.2 := by
    simpa [jetMap, mark] using congrArg Prod.snd hrun.actual
  have hy : y.1 = (G y.1.2, y.1.2) := Prod.ext he rfl
  refine ⟨p, y.1.2, hlen, hrun.positive, hne, hp.trans hy, hw, ?_⟩
  rw [hv]
  exact ht

/-- Exact limiting connection and trivial bounded kernel. All four
hypotheses concern the two positive rates and the two distinct
ordered positive amplitudes. -/
theorem limiting_connection (hα : 0 < α) (hL : 0 < L) (hβ : 0 < β) (h : L < H) :
    ∃ p : List (ℝ × ℝ), Connection α L β H p := by
  obtain ⟨G, _, _, _, hps⟩ := matched_schedules hα hL hβ h
  obtain ⟨n, p, r, hlen, hp, _, he, hs, ht⟩ := hps.exists
  have hleft := orbit_left_limit hα hL β H p
  have hright : Tendsto (orbit α L β H p) atTop (𝓝 0) := by
    apply orbit_right_limit
    rw [he]
    exact hs.converges
  exact ⟨p, by
    refine ⟨?_, hp, orbit_step _ _ _ _ _, hleft, hright, linear_left_limit hleft,
      linear_right_limit hright, kernel_of_transverse hα hL he hs ht⟩
    rintro rfl
    simp at hlen⟩

end Kirchhoff.Slow.Pendulum
