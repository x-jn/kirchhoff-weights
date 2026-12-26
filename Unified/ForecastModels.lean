module

public import Unified.ForecastCenterBounds
public import Unified.BootstrapModel

@[expose] public section

/-!
# Reading the model at every signed node

The last point of the previous edge and the first point of the
appended edge have the same energy. A recent passive label may have
different values in those two readings. Only an old passive label
is identified across them.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Start

open Cascade (Label)
open Cascade.Directions Stage Damping.Waits
open Damping.Extension (update)

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Restore.Clock σ p (M+1))
    (g : Start) (X : Label → ℕ → Pair) (E : ℝ) (loss : ℕ → ℝ)
    {α : ℝ} {K : ℕ} {B : c.Box}

def samples : Bootstrap.Parameters c.m (State Label) := fun e i =>
  if e.val < M then ⟨fun l => X l (c.stamp e i),update E loss (c.stamp e i)⟩
  else g.state (c.out M) (c.stamp e i - c.center M)

theorem before {e : Fin (M+1)} (he : e.val < M) (i : c.Time e) :
    c.stamp e i ≤ c.center M :=
  (c.stamp_mem e i).2.trans (c.strict.monotone he)

theorem after {e : Fin (M+1)} (he : ¬ e.val < M) (i : c.Time e) :
    c.center M ≤ c.stamp e i :=
  (c.strict.monotone (le_of_not_gt he)).trans (c.stamp_mem e i).1

theorem last_passive {e : Fin (M+1)} (he : ¬ e.val < M) (i : c.Time e)
    {d : c.Slot} {u : d.Local c.N} (hu : d.index u = c.stamp e i) :
    (g.samples c X E loss e i).z (c.slotLabel d) = g.centerZ c X d u := by
  rw [samples,ite_eq_right he,g.centerZ_after c X d u ((after c he i).trans_eq hu.symm),hu]

theorem old_passive (hb : g.b.old = oldLabels K M)
    (hj : ∀ l ∈ g.b.old, X l (c.center M) = g.t.z l)
    {e : Fin (M+1)} (i : c.Time e) (d : c.Slot) (u : d.Local c.N)
    (hl : (c.slotLabel d).1 + K + 3 ≤ M/4) (hu : d.index u = c.stamp e i) :
    (g.samples c X E loss e i).z (c.slotLabel d) = g.centerZ c X d u := by
  by_cases he : e.val < M
  · have hle := before c he i
    rw [samples,ite_eq_left he]
    change X (c.slotLabel d) (c.stamp e i) = _
    rcases hle.eq_or_lt with h | h
    · have hi : c.slotLabel d ∈ g.b.old := by rw [hb,mem_old]; exact hl
      rw [g.centerZ_shared c X d u (hu.trans h),ite_eq_left hi,h,hj _ hi]
    · rw [g.centerZ_before c X d u (hu.trans_lt h),hu]
  · exact g.last_passive c X E loss he i hu

theorem models (hb : g.b.old = oldLabels K M)
    (hj : ∀ l ∈ g.b.old, X l (c.center M) = g.t.z l)
    (ht : g.t.energy = update E loss (c.center M))
    (hX : ∀ e : Fin (M+1), e.val < M → ∀ i : c.Time e, ∀ l ∈ Restore.passive (M+1) e.val,
      ‖X l (c.stamp e i)‖ ≤ cutoff α c.short l.1)
    (hz : ∀ d : c.Slot, ∀ u : d.Local c.N,
      ‖g.centerZ c X d u‖ ≤ cutoff α c.short (c.slotLabel d).1)
    (hB : B.Z₀ = g.centerZ c X) (hE : B.E₀ = g.centerE c E loss) :
    Restore.Clock.Models (c := c) B (g.samples c X E loss) α K := by
  constructor
  · intro e i
    rw [samples,hE]
    split
    next he => exact (g.centerE_before c E loss ⟨c.stamp e i, Nat.lt_succ_of_le (c.stamp_le e i)⟩ (before c he i)).symm
    next he => exact (g.centerE_after c ht ⟨c.stamp e i, Nat.lt_succ_of_le (c.stamp_le e i)⟩ (after c he i)).symm
  · intro e i l hl
    refine ⟨?_,?_⟩
    · by_cases he : e.val < M
      · rw [samples,ite_eq_left he]
        exact hX e he i l hl
      obtain ⟨d,u,rfl,hu⟩ := c.passive_at e i hl
      rw [g.last_passive c X E loss he i hu]
      exact hz d u
    · intro h d u hdl hu
      subst l
      rw [hB]
      exact g.old_passive c X E loss hb hj i d u h hu

end Kirchhoff.Unified.Forecast.Start
