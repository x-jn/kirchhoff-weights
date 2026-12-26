module

public import Unified.ForecastRestored
public import Unified.ForecastCenter

@[expose] public section

/-!
# Unchanged and enlarged passive sets

The previous state is read through its signed section. Off its
support the chart is zero, so adjoining labels does not change the
two passive sums on any previous reading. On an appended reading
the model is supported on the retained labels alone.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade (Label)
open Cascade.Directions Stage Damping.Waits Finset
open Damping.Extension (update)

variable {σ : Type} {p M K : ℕ} [NeZero p] (c : Restore.Clock σ p M)
    {α β E : ℝ} {ε : ℕ → ℝ} {z : c.Path} {loss : ℕ → ℝ}

/-- A zero extension does not change the active parameter. -/
theorem enlarge {I J : Finset Label} {x : State Label} (β : ℝ) (h : I ⊆ J)
    (hz : ∀ i ∈ J, i ∉ I → x.z i = 0) :
    parameter J β x = parameter I β x := by
  have hc (f : ℝ × ℝ → ℝ) (hf : f 0 = 0) : component I f x.z = component J f x.z := by
    refine sum_subset h (fun i hi hi' => ?_)
    simp [hz i hi hi', hf]
  rw [parameter, parameter, hc Prod.fst rfl, hc Prod.snd rfl]

theorem old_on_edge (K M : ℕ) : oldLabels K M ⊆ Restore.passive (M+1) M :=
  fun _ hi => mem_sdiff.mpr ⟨old_mem hi, fun ha => disjoint_left.mp (old_disjoint K M) ha hi⟩

theorem Start.param_eq (g : Start) (ho : g.b.old = oldLabels K M) (n s : ℕ) :
    parameter (Restore.passive (M+1) M) g.b.β (g.state n s) = g.param n s := by
  change _ = parameter g.b.old g.b.β (g.state n s)
  refine enlarge _ (by rw [ho]; exact old_on_edge K M) ?_
  exact fun i _ hi => trajectory_new hi _ _ _ _ _

theorem off_support (β : ℝ) (ε : ℕ → ℝ) (z : c.Path) (e : Fin M) (i : c.Time e)
    {l : Label} (hl : l ∉ Restore.support M) : c.state β ε z (c.stamp e i) l = 0 := by
  have ho : c.omitted (c.stamp e i) ∈ Restore.support M := by
    rw [Restore.Clock.omitted,c.mark_stamp]
    exact Restore.active_subset e.isLt (Restore.low_mem _ _)
  have hn : l ≠ c.omitted (c.stamp e i) := by rintro rfl; exact hl ho
  rw [Restore.Clock.state,Restore.sectionPair_other hn,Restore.Clock.chart,c.read_off _ hl]
  rfl

theorem prior_small (h : c.Matches z) (hs : c.Small α z) (β : ℝ) (ε : ℕ → ℝ)
    (e : Fin M) (i : c.Time e) (l : Label) (hl : l ∈ Restore.passive (M+1) e.val) :
    ‖c.state β ε z (c.stamp e i) l‖ ≤ cutoff α c.short l.1 := by
  by_cases hmem : l ∈ Restore.support M
  · exact (c.passive_small β ε h hs e i).2 l (mem_sdiff.mpr ⟨hmem,(mem_sdiff.mp hl).2⟩)
  rw [off_support c β ε z e i hmem,norm_zero]
  exact (Real.exp_pos _).le

theorem prior_parameter (e : Fin M) (i : c.Time e)
    (hε : |ε (c.stamp e i)| = 1) (hm : 0 ≤ c.margin β z (c.stamp e i))
    (hE : z.2.2 = energyUpdate E loss c.N) :
    parameter (Restore.passive (M+1) e.val) β
      ⟨c.state β ε z (c.stamp e i), update E loss (c.stamp e i)⟩ =
      c.parameters β ε z e i := by
  have ho : c.omitted (c.stamp e i) ∈ Cascade.activeAt e.val := by
    rw [Restore.Clock.omitted,c.mark_stamp]
    exact Restore.low_mem _ _
  have he : Damping.Arcs.energy (Restore.support M) β (c.posAt β ε z (c.stamp e i))
      (c.velAt β ε z (c.stamp e i)) 0 = c.energyAt z (c.stamp e i) :=
    Restore.sectionPair_energy (Restore.active_subset e.isLt ho) hε hm (fun _ _ => rfl)
  have hsub : Restore.passive M e.val ⊆ Restore.passive (M+1) e.val := by
    intro l hl
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hl
    exact mem_sdiff.mpr ⟨Restore.mem_support.mpr
      ((Restore.mem_support.mp h₁).trans (Nat.lt_succ_self M)),h₂⟩
  rw [enlarge _ hsub,Restore.Clock.parameters,Damping.Arcs.parameter,Damping.Arcs.activeEnergy,
    he,c.energyAt_eq z (c.stamp_le e i),hE]
  · rfl
  · intro l hl hn
    exact off_support c β ε z e i (fun ht => hn (mem_sdiff.mpr ⟨ht,(mem_sdiff.mp hl).2⟩))

end Kirchhoff.Unified.Forecast
