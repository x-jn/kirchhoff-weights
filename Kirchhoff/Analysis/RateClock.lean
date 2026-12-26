module

public import Kirchhoff.Analysis.Rate
public import Kirchhoff.Analysis.Terminal
public import Kirchhoff.Analysis.Clock
public import Kirchhoff.Cascade.Slots

@[expose] public section

/-!
# Spectral rate from the physical time and frequency arrays

Only finite arcs need timing estimates. The limiting durations used in the
spectral rate theorem are selected by the same extraction as the trajectory.
-/

noncomputable section

set_option linter.concreteInstances false

namespace Kirchhoff.Terminal.Approximation.Witness

open Cascade (Label)
open Cascade.Frequencies (Admissible)
open Set Filter
open scoped Topology

variable {β E a l u f g : ℝ} {J C R : ℕ} {P : Approximation β E} {w : P.Extraction}
variable {Ω : Label → ℝ} [Cascade.Growth] [Cascade.Speed a]

/-- It is enough to bound the physical durations of the finite solutions
on their actual generation ranges, before zero extension. -/
theorem wave_rate_finite (hw : Witness w)
    (h : Admissible R Ω) (ha : 1 < a) (hJ : 1 ≤ J)
    (hl : 0 < l) (hu : 0 < u) (hf : 0 < f) (hg : 0 < g)
    (hd : ∀ N j, j < N → P.d N j ∈ Icc (Clock.lower J a R l j) (Clock.upper J C a R u j))
    (hslot : P.slot = Cascade.Frequencies.slot h.embedding)
    (hΩ : ∀ i : Label, f * a^i.1 ≤ Ω i ∧ Ω i ≤ g * a^i.1) :
    Rate.TwoSided w.endTime w.wave := by
  have hl' : 0 < 4 * l := by positivity
  have hu' : 0 < 4 * (6 + 2 * (C : ℝ)) * u := by positivity
  refine hw.wave_rate ha (Nat.cast_pos.mpr h.pos) hJ hl' hu'
    (show 0 < f / 2 by positivity) (show 0 < 3 * g / 2 by positivity) ?_ ?_
  · intro j
    have he : ∀ᶠ N in atTop, P.d (w.φ N) j ∈
        Icc (Clock.lower J a R l j) (Clock.upper J C a R u j) :=
      (w.strict.tendsto_atTop.eventually (eventually_gt_atTop j)).mono fun _ hN => hd _ _ hN
    exact isClosed_Icc.mem_of_tendsto (w.lim_d j) he
  · rw [hslot]
    exact h.slot_shape (fun i => (hΩ i).1) (fun i => (hΩ i).2)

/-- Use the same chronological waiting counts, physical scale, and positive
short-arc duration bounds on all finite systems. Each normalized duration is
converted to physical time with the denominator for its incident edge. -/
theorem wave_rate_steps (hw : Witness w)
    (h : Admissible R Ω) (ha : 1 < a) (hJ : 1 ≤ J)
    (hl : 0 < l) (hlu : l ≤ u) (hf : 0 < f) (hg : 0 < g)
    {wait : ℕ → ℕ} {τ σ : ℕ → ℕ → ℝ}
    (hwait : ∀ m, wait m ∈ Icc (Cascade.Waiting.base J m) (Cascade.Waiting.base J m + C))
    (hτ : ∀ N m, m < 4*N → ∀ k, k < Cascade.Trial.length wait m →
      τ N (Cascade.Trial.offset wait m + k) ∈ Icc l u)
    (hσ : ∀ N m, m < 4*N → ∀ k, k < Cascade.Trial.length wait m →
      σ N (Cascade.Trial.offset wait m + k) = R*a^(m/4))
    (hd : P.d = Clock.duration wait (fun N s => τ N s / σ N s))
    (hslot : P.slot = Cascade.Frequencies.slot h.embedding)
    (hΩ : ∀ i : Label, f * a^i.1 ≤ Ω i ∧ Ω i ≤ g * a^i.1) :
    Rate.TwoSided w.endTime w.wave := by
  have hR : 0 < (R : ℝ) := Nat.cast_pos.mpr h.pos
  refine hw.wave_rate_finite (C := C) h ha hJ hl (hl.trans_le hlu) hf hg ?_ hslot hΩ
  intro N j hj
  rw [hd]
  exact Clock.bounds hJ ha hR hl hlu hwait (Clock.step_bound ha hR (hτ N) (hσ N)) hj

/-- The finite trajectory constructor records the duration envelopes and the
two slots explicitly. These identities and the ideal frequency box suffice
to specialize the rate to that constructor. -/
theorem wave_rate_clock (hw : Witness w)
    (h : Admissible R Ω) (ha : 1 < a) (hJ : 1 ≤ J)
    (hl : 0 < l) (hu : 0 < u) (hf : 0 < f) (hg : 0 < g)
    (hslot : P.slot = Cascade.Frequencies.slot h.embedding)
    (hlo : P.lo = Clock.lower J a R l)
    (hhi : P.hi = Clock.upper J C a R u)
    (hΩ : ∀ i : Label, f * a^i.1 ≤ Ω i ∧ Ω i ≤ g * a^i.1) :
    Rate.TwoSided w.endTime w.wave := by
  refine hw.wave_rate_finite (C := C) h ha hJ hl hu hf hg ?_ hslot hΩ
  intro N j hj
  rw [← hlo, ← hhi]
  exact P.duration N j hj

end Kirchhoff.Terminal.Approximation.Witness

namespace Kirchhoff.Terminal.Approximation

/-- From finite trajectories with the fixed passive envelope and the physical timing
bounds, one extraction suffices for the solution and its entire family of
spectral rates. -/
theorem limit_with_rate {β E a l u f g : ℝ} {J C R : ℕ} {Ω : Cascade.Label → ℝ}
    [Cascade.Growth] [Cascade.Speed a] (P : Approximation β E) (h : Cascade.Frequencies.Admissible R Ω)
    (ha : 1 < a) (hJ : 1 ≤ J) (hl : 0 < l) (hu : 0 < u) (hf : 0 < f) (hg : 0 < g)
    (hslot : P.slot = Cascade.Frequencies.slot h.embedding)
    (hlo : P.lo = Clock.lower J a R l)
    (hhi : P.hi = Clock.upper J C a R u)
    (hΩ : ∀ i : Cascade.Label, f * a^i.1 ≤ Ω i ∧ Ω i ≤ g * a^i.1) :
    ∃ w : P.Extraction, Witness w ∧ Rate.TwoSided w.endTime w.wave := by
  obtain ⟨w, hw⟩ := P.limit
  exact ⟨w, hw, hw.wave_rate_clock h ha hJ hl hu hf hg hslot hlo hhi hΩ⟩

end Kirchhoff.Terminal.Approximation
