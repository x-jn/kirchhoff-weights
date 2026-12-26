module

public import Kirchhoff.Cascade.TrialRoute
public import Kirchhoff.Cascade.TrialCalibration
public import Kirchhoff.Cascade.EdgeSampling
public import Kirchhoff.Cascade.ReferenceSections
public import Kirchhoff.Cascade.CutEstimates

@[expose] public section

set_option linter.concreteInstances false

/-!
# Trial tables obtained by sampling the finite list of edge profiles

The profile type includes the sign choice. It is independent of the
truncation and the waiting sequence. The reference and all trial
quantities are evaluated in the same source-frame convention.
-/

noncomputable section

namespace Kirchhoff.Cascade.EdgeSampling

open EdgeTypes Factors Modal Trial
open Gluing (Pair)
open Filter BoundedContinuousFunction

abbrev Marks (p : ℕ) (σ : Type*) := ∀ k : K p σ, Mark.Coords (r k)

variable {p : ℕ} [NeZero p] {σ : Type*}
  {N J s₀ K₀ : ℕ} {w : ℕ → ℕ} {β E a f g α μ κ D L U m v ρ R₀ B : ℝ}
  {b : Values p} {tag : ℕ → σ} {c : Cuts p σ} {x : Points p σ}
  {z z' : Marks p σ} {ν B₀ H₀ : K p σ → ℝ}

/-- A trial with the physical frequencies and prescribed Gaussian box. -/
def trialData [Kirchhoff.Cascade.Growth] (β E a f g α κ U D : ℝ) (b : Values p) (tag : ℕ → σ)
    (x : Points p σ) (z z' : Marks p σ) (J s₀ N : ℕ) (w : ℕ → ℕ) :
    Data N w Pair :=
  Reference.data I (kind_card p tag) (fun k i => x k i)
    (Reference.shared I z z' (kind (N := N) p tag)) w (δ κ J) α (R α J)
    (Far.slowBound β E a U D) (Frequencies.ρ s₀ (Ω a f g b) a)


/-- Section maps and variational operators in physical slot order. -/
abbrev maps (β E a f g : ℝ) (b : Values p) (c : Cuts p σ) : Active.Maps (S (p := p) (σ := σ)) :=
  fun k => (c k).F (base β E a f g b k)

abbrev derivatives (β E a f g : ℝ) (b : Values p) (c : Cuts p σ) (x : Points p σ) :
    Active.Derivatives (S (p := p) (σ := σ)) :=
  fun k => (c k).A (base β E a f g b k) (x k)

theorem trialData_ref [Kirchhoff.Cascade.Growth] :
    (trialData β E a f g α κ U D b tag x z z' J s₀ N w).ref = table tag x := rfl

theorem trialData_reference [Kirchhoff.Cascade.Growth] (s : Node N w) :
    Active.reference I (kind_card p tag)
      (trialData β E a f g α κ U D b tag x z z' J s₀ N w) s =
      x (kind p tag s.1) (Wiring.time s).val :=
  extract_table tag x s

theorem trialData_along [Kirchhoff.Cascade.Growth]
    (ho : ∀ k, (c k).Orbit (base β E a f g b k) (x k)) :
    Active.Along I (kind_card p tag) (trialData β E a f g α κ U D b tag x z z' J s₀ N w)
      (maps β E a f g b c) (derivatives β E a f g b c x) :=
  Reference.along (kind := kind (N := N) p tag) (z := fun k i => x k i)
    (F := maps β E a f g b c) (A := derivatives β E a f g b c x)
    I (kind_card p tag) (fun k i => (ho k).along i)


/-- The global rate of the active solve can be chosen below the rate
of each particular bilateral continuation. -/
theorem converges [Finite σ]
    (he : ∀ k, (c k).Continued (ν k) (B₀ k) (H₀ k)
      (base β E a f g b k) (x k) (z k) (z' k))
    (hμ : ∀ k, μ ≤ ν k) :
    ∃ B : ℝ, 0 ≤ B ∧ Reference.Converges (fun k n => x k n) z z' μ B := by
  obtain ⟨B,hB⟩ := (Set.finite_range B₀).bddAbove
  refine ⟨max 0 B, le_max_left .., ?_⟩
  intro k i
  have hbound : B₀ k ≤ max 0 B := (hB (Set.mem_range_self k)).trans (le_max_right ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le)
  split
  · next hi => exact (he k).geometric.left_profile_bound (hμ k) hi
  · next hi => exact (he k).geometric.right_profile_bound (hμ k) (lt_of_not_ge hi)

theorem regular [Finite σ]
    (he : ∀ k, (c k).Continued (ν k) (B₀ k) (H₀ k)
      (base β E a f g b k) (x k) (z k) (z' k)) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ k, (c k).Regular (base β E a f g b k) (x k) C R :=
  Cut.finite_regular (ι := Axis) (r := r) (k := t) (b := c) (p := base β E a f g b)
    (x := x) (fun k => (he k).inside)


/-- The central flight of any one profile gives the compatibility of
the common duration bounds. -/
theorem window_duration (tag : ℕ → σ)
    (hw : ∀ k, (c k).Windows (base β E a f g b k) (x k) D m v ρ R₀)
    (hρ : 0 < ρ) (hR : 0 ≤ R₀) : ρ ≤ D := by
  let k := atIndex p tag 0
  have hg := (hw k).middle (x k 0) (by simpa using hR)
  have h := hg.duration (show (c k).fly.time (base β E a f g b k, x k 0) ∈
      Set.Icc _ _ from ⟨sub_le_self _ hρ.le, le_add_of_nonneg_right hρ.le⟩)
  exact h.1.trans h.2

theorem eventually_small_inputs (hκ : 0 < κ) (hR : 0 < R₀) :
    ∀ᶠ J : ℕ in atTop, ∀ j, δ κ J j ≤ R₀ := by
  filter_upwards [Residual.uniform_small hκ 1 hR] with J h j
  rw [one_mul] at h
  exact (Residual.delta_antitone hκ.le (Nat.zero_le _)).trans h

theorem trialData_decay [Kirchhoff.Cascade.Growth]
    (hj : Reference.Joined I z z' (kind (N := N) p tag))
    (hl : Reference.Supported I z) (hr : Reference.Supported I z')
    (hx : Reference.Converges (fun k n => x k n) z z' μ B) :
    Residual.ReferenceDecay (trialData β E a f g α κ U D b tag x z z' J s₀ N w) μ B :=
  Reference.decay (kind_card p tag) hj hl hr hx

theorem trialData_tails [Kirchhoff.Cascade.Growth]
    (hl : Reference.Supported I z) (hr : Reference.Supported I z')
    (hx : Reference.Converges (fun k n => x k n) z z' μ B) :
    Active.TailDecay I (kind_card p tag)
      (trialData β E a f g α κ U D b tag x z z' J s₀ N w) μ B :=
  Reference.tails I (kind_card p tag) hl hr hx

theorem trialData_margin [Kirchhoff.Cascade.Growth] (hframe : ∀ k, (c k).frame = CutFrame.frame (phase k))
    (hR : 0 ≤ R₀)
    (hw : ∀ k, (c k).Windows (base β E a f g b k) (x k) D m v ρ R₀)
    (s : Node N w) :
    2*m^2 ≤ Mark.margin β E 0 0 (activeMark s)
      (fun i => (trialData β E a f g α κ U D b tag x z z' J s₀ N w).ref s i.val) :=
  Reference.cut_margin I (kind_card p tag) (fun k => CutFrame.axis (phase k)) hframe hR hw s
    |>.trans' (by nlinarith [sq_nonneg m])


/-- The finite family of complete marked orbits, before choosing
the waiting times or the length of the finite trajectory. -/
structure Family (β E a f g D m v ρ R₀ μ : ℝ) (b : Values p) (tag : ℕ → σ)
    (c : Cuts p σ) (x : Points p σ) (z z' : Marks p σ)
    (ν B₀ H₀ : K p σ → ℝ) (A : ℕ → PassiveRoute.Piece)
    (P Q : Active.Periods (S (p := p) (σ := σ))) : Prop where
  frame : ∀ k, (c k).frame = CutFrame.frame (phase k)
  continued : ∀ k, (c k).Continued (ν k) (B₀ k) (H₀ k)
    (base β E a f g b k) (x k) (z k) (z' k)
  rate : ∀ k, μ ≤ ν k
  windows : ∀ k, (c k).Windows (base β E a f g b k) (x k) D m v ρ R₀
  left : Reference.Supported I z
  right : Reference.Supported I z'
  joined : ∀ N, Reference.Joined I z z' (kind (N := N) p tag)
  samples : Samples β E a f g b tag c x A
  profiles : Active.Profiles (derivatives β E a f g b c x) P Q μ
  geometry : ∀ N : ℕ, ∀ w : ℕ → ℕ, Active.Geometry I (kind_card (N := N) p tag) P Q
    (PassiveRoute.route a f g b A) w


variable {A : ℕ → PassiveRoute.Piece} {P Q : Active.Periods (S (p := p) (σ := σ))}

theorem Family.orbit (h : Family β E a f g D m v ρ R₀ μ b tag c x z z' ν B₀ H₀ A P Q)
    (k : K p σ) : (c k).Orbit (base β E a f g b k) (x k) :=
  (h.continued k).toOrbit

end Kirchhoff.Cascade.EdgeSampling
