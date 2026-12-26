module

public import Kirchhoff.Cascade.CutPeriods
public import Kirchhoff.Cascade.CutProfile
public import Kirchhoff.Cascade.TrialCriterion

@[expose] public section

/-!
# The variational inputs from a finite family of continued cuts

Each signed edge type uses the source section throughout. The physical
derivative at an endpoint has the supported return block and, on a
switch, the passive transfer for the remaining pair. Both derivatives
are conjugated into the same slot order before applying the full-line
test. The rate in this test can be fixed before the waits and the
number of generations.
-/

noncomputable section

namespace Kirchhoff.Cascade.EdgeTypes

open Modal Modal.Mark MarkTemplates BoundedContinuousFunction

variable {p : ℕ} {σ : Type*}

/-- The two period tables share a single slot order on every edge. -/
def periods (B : K p σ → Bool → Return) (q : K p σ → Bool → Point)
    (H : ∀ k : K p σ, Axis k → ℝ) (c : K p σ → Bool → ℝ) (d : Bool) :
    Trial.Active.Periods (S (p := p) (σ := σ)) :=
  fun k => period k d (B k d) (q k d) (H k) (c k d)

variable {b : ∀ k : K p σ, Cut (r k) (t k)}
    {x : ∀ k : K p σ, ℤ →ᵇ Coords (r k)} {ν C D : K p σ → ℝ}
    {B : K p σ → Bool → Return} {q : K p σ → Bool → Point}
    {z : ℝ × ℝ} {H : ∀ k : K p σ, Axis k → ℝ}
    {c : K p σ → Bool → ℝ} {μ : ℝ}

/-- The two geometric conditions here are on the supported return and
the scalar Hill trace at the off-support frequency. -/
theorem periods_hyperbolic
    (hb : ∀ k d, q k d ∈ (B k d).source)
    (hf : ∀ k d i, (q k d).1.2 i ≠ 0)
    (hs : ∀ k d, Hyperbolic.Saddle ((B k d).internalBlock (q k d) free))
    (ht : ∀ k d, 0 ≤ (B k d).time (q k d))
    (hout : ∀ k d j, j ∉ Set.range (pair k d) → 2 < |Hill.trace
      (Hill.profile (q k d).1.1.1 (q k d).1.2 (start (q k d))) ((B k d).time (q k d))
      (H k j / c k d)|) (d : Bool) (k : K p σ) (i : S k) :
    MarkedFrames.Block (periods B q H c d k i) :=
  period_hyperbolic (hb k d) (hf k d) (hs k d) (ht k d) (hout k d) i


/-- The period used at either end is required to lie in the window
of the corresponding cut. This identifies the same return even when
several positive crossings occur during a period. -/
theorem periods_derivative
    (hcut : ∀ k, (b k).Continued (ν k) (C k) (D k) (z,H k) (x k)
      (included k (q k false)) (included k (q k true)))
    (hframe : ∀ k, (b k).frame = CutFrame.frame (phase k))
    (hb : ∀ k d, q k d ∈ (B k d).source)
    (hz : ∀ k d, (q k d).1.1 = z)
    (hH : ∀ k d i, H k (pair k d i) = c k d * (q k d).1.2 i)
    (hc : ∀ k d, c k d ≠ 0)
    (hl : ∀ k, (B k false).time (q k false) / c k false ∈ (b k).left.window)
    (hr : ∀ k, (B k true).time (q k true) / c k true ∈ (b k).right.window) :
    (∀ k v i, fderiv ℝ (fun y => (b k).map 0 ((z,H k),y))
      (included k (q k false)) v i = periods B q H c false k i (v i)) ∧
    (∀ k v i, fderiv ℝ (fun y => (b k).map 2 ((z,H k),y))
      (included k (q k true)) v i = periods B q H c true k i (v i)) := by
  constructor
  · intro k v i
    have h := (hcut k).first
    rw [← hz k false] at h ⊢
    exact left_derivative h (hb k false) (hH k false) (hc k false) (hl k) v i
  · intro k v i
    have h := (hcut k).last
    rw [← hz k true] at h ⊢
    exact right_derivative h (hframe k) (hb k true) (hH k true) (hc k true) (hr k) v i


section Profiles

variable
    (hcut : ∀ k, (b k).Continued (ν k) (C k) (D k) (z,H k) (x k)
      (included k (q k false)) (included k (q k true)))
    (hframe : ∀ k, (b k).frame = CutFrame.frame (phase k))
    (hb : ∀ k d, q k d ∈ (B k d).source)
    (hz : ∀ k d, (q k d).1.1 = z)
    (hH : ∀ k d i, H k (pair k d i) = c k d * (q k d).1.2 i)
    (hc : ∀ k d, c k d ≠ 0)
    (hl : ∀ k, (B k false).time (q k false) / c k false ∈ (b k).left.window)
    (hr : ∀ k, (B k true).time (q k true) / c k true ∈ (b k).right.window)
    (hblock : ∀ d k i, MarkedFrames.Block (periods B q H c d k i))

include hcut hframe hb hz hH hc hl hr hblock

/-- The common spectral and geometric rate is specified before solving
the finite matching problem. -/
theorem profiles
    (hμ : ∀ k, μ ≤ ν k)
    (hgap : ∀ d k, UniformInverse.Profile.Gap μ
      (fun i => (MarkedFrames.axes (periods B q H c d k i)).b)
      (fun i => (MarkedFrames.axes (periods B q H c d k i)).b⁻¹)) :
    Trial.Active.Profiles (S := S (p := p) (σ := σ)) (fun k => (b k).A (z,H k) (x k))
      (periods B q H c false) (periods B q H c true) μ := by
  obtain ⟨hL,hR⟩ := periods_derivative hcut hframe hb hz hH hc hl hr
  obtain ⟨h₀,h₁,h₂⟩ := Cut.pullback_gap hcut hμ (hblock false) (hblock true)
    (hgap false) (hgap true) hL hR
  exact ⟨h₀,h₁,h₂,hblock false,hblock true⟩

/-- A finite list also admits a common positive rate if the initial
geometric rates were selected separately. -/
theorem finite_profiles [Finite σ] (hν : ∀ k, 0 < ν k) :
    ∃ μ : ℝ, 0 < μ ∧ (∀ k, μ ≤ ν k) ∧
      Trial.Active.Profiles (S := S (p := p) (σ := σ)) (fun k => (b k).A (z,H k) (x k))
        (periods B q H c false) (periods B q H c true) μ := by
  obtain ⟨hL,hR⟩ := periods_derivative hcut hframe hb hz hH hc hl hr
  obtain ⟨μ,hμ,hm,_,_,h₀,h₁,h₂⟩ := Cut.finite_pullback hcut hν
    (hblock false) (hblock true) hL hR
  exact ⟨μ,hμ,hm,h₀,h₁,h₂,hblock false,hblock true⟩

end Profiles

variable [NeZero p] {N : ℕ} {w : ℕ → ℕ} {tag : ℕ → σ}

/-- At a duplicated mark the parameters, point and physical period
agree. The two return windows themselves may differ. -/
theorem periods_shared
    (hb : ∀ k d, q k d ∈ (B k d).source)
    (hj : ∀ m, q (atIndex p tag m) true = q (atIndex p tag (m+1)) false)
    (ht : ∀ m, (B (atIndex p tag m) true).time (q (atIndex p tag m) true) =
      (B (atIndex p tag (m+1)) false).time (q (atIndex p tag (m+1)) false))
    (e f : Wiring.Edge N) (hef : f.val = e.val + 1) :
    periods B q H c true (kind p tag e) (I (kind p tag e)) =
      periods B q H c false (kind p tag f) (I (kind p tag f)) := by
  have hj' : q (kind p tag e) true = q (kind p tag f) false := by
    rw [kind, kind, hef]
    exact hj _
  have ht' : (B (kind p tag e) true).time (q (kind p tag e) true) =
      (B (kind p tag f) false).time (q (kind p tag f) false) := by
    rw [kind, kind, hef]
    exact ht _
  have hb' := hb (kind p tag e) true
  rw [periods, periods, period_internal, period_internal]
  rw [hj'] at hb' ht' ⊢
  exact internal_eq hb' (hb _ _) ht'

end Kirchhoff.Cascade.EdgeTypes
