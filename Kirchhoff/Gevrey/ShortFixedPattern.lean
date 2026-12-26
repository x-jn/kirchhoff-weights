module

public import Kirchhoff.Gevrey.Orbit
public import Kirchhoff.Gevrey.FixedResidualCut
public import Kirchhoff.Gevrey.ShortFixedUniform

@[expose] public section

/-!
# Short-arc estimates on all trial boxes of a single pattern

The nominal time is evaluated on the same trial input as the true step.
It is also evaluated on the sampled reference for the ideal passive matrix.
The choices work for every waiting sequence and every finite cutoff.

Adapted from Jianuo Xu, Cascade/TrialEdgeCut, FarParameters and TrialCalibration,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.Gevrey.ShortFixed

open Kirchhoff.Cascade

open Trial EdgeTypes EdgeSampling Set Filter
open Gluing (Pair)

variable {b : Box} {k N S J : ℕ} {w : ℕ → ℕ} (p : Pattern b k)

open Pattern (nominal)

theorem pattern_margin (J S : ℕ) (s : Node N w) :
    2*b.d^2 ≤ Modal.Mark.margin b.β b.E 0 0 (activeMark s)
      (fun i => (p.data J S N w).ref s i.val) :=
  Reference.cut_margin I (kind_card p.p p.tag) (fun a => CutFrame.axis (phase a))
    p.family.frame b.hd.le p.family.windows s
    |>.trans' (by nlinarith [sq_nonneg b.d])

theorem pattern_reference (J S N : ℕ) (w : ℕ → ℕ) (he : Scale.eps J ≤ b.d) :
    let d := p.data J S N w
    Far.Reference b.β b.E b.a (b.d/2) b.D b.d b.d (b.d/2) p.freq d (nominal p) ∧
    (d.box.Nonempty → Far.Bracket b.β b.E b.a b.D b.d (b.d/2)
      p.freq d (nominal p) (nominal p d.ref)) := by
  intro d
  have href (s : Node N w) : Active.reference I (kind_card p.p p.tag) d s =
      p.x (kind p.p p.tag s.1) (Wiring.time s).val :=
    extract_table p.tag p.x s
  obtain ⟨br,hbr,hseg,ht⟩ := trial_branches_of_ref (d := d) (c := p.cuts) (x := p.x)
    (b := p.b) b.ha₀ b.hα.le (fun _ => (Scale.eps_pos J).le) (fun _ => he)
    p.family.frame p.family.windows p.tag href (pattern_margin p J S)
  have hr := hbr.reference (l := b.d/2) (by linarith) (half_le_self b.hd.le)
  refine ⟨⟨hr.margin, ?_, ?_⟩, ?_⟩
  · intro s t st
    simp only [nominal, ← ht s t st]
    exact hr.continuous s t st
  · intro x hx s t st
    rw [nominal, ← ht s t st]
    exact hr.window x hx s t st
  · intro hne
    have hb := hbr.bracket hseg hne (half_le_self b.hd.le)
    constructor
    · intro s t st
      rw [nominal, ← ht s t st]
      exact hb.zero s t st
    · intro x hx s t st q
      simp only [nominal, ← ht s t st]
      exact hb.window x hx s t st q

theorem pattern_cell (J S N : ℕ) (w : ℕ → ℕ) :
    let d := p.data J S N w
    Far.CellMatch b.β b.E b.a k p.route p.freq d (nominal p d.ref) := by
  intro d
  exact p.family.samples.cellMatch_of_time b.ha₀ p.family.orbit p.family.frame
    (show d.ref = table p.tag p.x from rfl) (fun _ _ _ => rfl)

/-- Includes the full coefficient and weighted-energy control on each
arc. The conclusion also holds at terminal nodes. -/
def PatternBounds (J : ℕ) (hΩ : Frequencies.Admissible S p.freq)
    (N : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ x ∈ (p.data J S N w).box, ∀ s,
    Bounds b.β b.E (Far.activeMax b.a b.U) b.d b.D (b.L/2) (Scale.eps J ^ 2)
      (p.ω hΩ) (Pattern.σ b S)
      x s (Far.idealRates p.freq b.a s)

theorem eventually_pattern_bounds : ∀ᶠ J : ℕ in atTop, ∀ {S N : ℕ} {w : ℕ → ℕ},
    Real.exp (4 * (J:ℝ)) ≤ (S:ℝ) → ∀ hΩ : Frequencies.Admissible S p.freq,
    PatternBounds p J hΩ N w := by
  filter_upwards [eventually_bounds b.ha b.hshift b.hratio b.hr b.hβ.1 b.hE.1.le b.hd
    b.hL b.hU b.D] with J hJ S N w hS hΩ x hx s
  exact hJ hS hΩ (fun i => (p.bounds i).1) (fun i => (p.bounds i).2)
    (D := p.data J S N w) rfl rfl b.hα.le hx s (pattern_margin p J S s)

theorem PatternBounds.estimates {p : Pattern b k} {hΩ : Frequencies.Admissible S p.freq}
    (h : PatternBounds p J hΩ N w) :
    FixedResidual.ArcEstimates b.β b.E b.a b.L b.U b.D b.d (Scale.eps J) p.freq
      (p.ω hΩ) (Pattern.σ b S)
      (p.data J S N w) :=
  fun x hx s => (h x hx s).estimates

/-- A simultaneous continuous crossing time on the whole trial box.
The returned comparison uses precisely the clock of the cut, also used
in the active variational equations. -/
theorem eventually_pattern_flights :
    ∀ᶠ J : ℕ in atTop, ∀ {S N : ℕ} {w : ℕ → ℕ},
    Real.exp (4 * (J:ℝ)) ≤ (S:ℝ) → ∀ hΩ : Frequencies.Admissible S p.freq,
    PatternBounds p J hΩ N w ∧
    ∃ time : Active.Stops N w,
      (∀ s t, Step s t → ContinuousOn (fun x => time x s) (p.data J S N w).box) ∧
      FixedResidual.Flights b.β b.E b.a b.L b.U (b.d/2) b.D b.d b.d (b.d/2)
        (Scale.eps J) p.freq (p.ω hΩ) (Pattern.σ b S) (p.data J S N w) (nominal p) time := by
  filter_upwards [eventually_pattern_bounds p, FixedResidual.eventually_errors b.β b.E b.a
    b.U b.D b.d b.hL b.hd b.hd b.hd] with J hbounds herr S N w hS hΩ
  have hb := hbounds (N := N) (w := w) hS hΩ
  have href := (pattern_reference p J S N w herr.small).1
  refine ⟨hb, ?_⟩
  exact exists_continuous_flights (η := Far.idealRates p.freq b.a)
    (ε := fun _ => Scale.eps J ^ 2) (half_pos b.hd).le le_rfl b.hd (half_pos b.hd).le
    href.continuous hb.estimates href.window (fun _ => herr.velocity) (fun _ => herr.time)

#print axioms pattern_reference
#print axioms pattern_cell
#print axioms eventually_pattern_bounds
#print axioms eventually_pattern_flights

end Kirchhoff.Gevrey.ShortFixed

namespace Kirchhoff.Gevrey.Pattern

open Cascade Trial ShortFixed Filter

variable {b : Box} {k : ℕ} (p : Pattern b k)

/-- Every trial in every finite problem admits the stated true short arcs.
The same time function, continuous on the entire trial box at each actual
step, works for the active equations and every passive transfer. -/
theorem eventually_short :
    ∀ᶠ J : ℕ in atTop, ∀ {S N : ℕ} {w : ℕ → ℕ},
      Real.exp (4 * (J:ℝ)) ≤ (S:ℝ) → ∀ hΩ : Frequencies.Admissible S p.freq,
      ∃ time : Active.Stops N w,
        (∀ s t, Step s t → ContinuousOn (fun x => time x s) (p.data J S N w).box) ∧
        ∀ x ∈ (p.data J S N w).box, p.Short J hΩ x (time x) := by
  filter_upwards [eventually_pattern_flights p] with J hJ S N w hS hΩ
  obtain ⟨hb,time,hct,hf⟩ := hJ (N := N) (w := w) hS hΩ
  exact ⟨time,hct,fun x hx => ⟨hb x hx,hf x hx⟩⟩

#print axioms eventually_short

end Kirchhoff.Gevrey.Pattern
