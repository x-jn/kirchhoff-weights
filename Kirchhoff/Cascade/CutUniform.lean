module

public import Kirchhoff.Cascade.CutAssembly
public import Kirchhoff.Cascade.CutWindows

@[expose] public section

/-!
# Simultaneous windows before choosing the periodic factors

Choose a common decay bound, duration ceiling and positive reserves for
all four active families. The neighbourhood used for this choice is
pulled back to the actual frequency templates. Its definition includes
all visits of each two-sided orbit, including arbitrarily long waits.
-/

noncomputable section

namespace Kirchhoff.Cascade.CutAssembly

open Set Filter Factors MarkTemplates
open scoped Topology

variable {a f g β E : ℝ} {y : Key → Pair} {T : Key → ℝ}
  (P : System a f g β E y T)

def room (d D : ℝ) : Set EdgeData :=
  {e | e ∈ U P ∧
    (P e.1).b.Windows (Cut.params β E (active e)) ((P e.1).x (active e)) D d d d d}

structure Bounds (d D : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1
  large : 1 ≤ D
  rate : ∀ r, d ≤ (P r).μ
  amplitude : ∀ r, (P r).C ≤ D
  inverse : ∀ r, (P r).K ≤ D
  near : ∀ r : Fin 4, Profile.template a f g r ⁻¹' room P d D ∈ 𝓝 (fun _ => 1)


theorem Family.windows_near {r : Fin 4} (p : Family a f g β E y T r) :
    ∃ D m v ρ R : ℝ, 0 < D ∧ 0 < m ∧ 0 < v ∧ 0 < ρ ∧ 0 < R ∧
      ∀ᶠ h in 𝓝 (active (Profile.nominal a f g r)),
        p.b.Windows (Cut.params β E h) (p.x h) D m v ρ R :=
  Cut.uniform_windows (b := p.b) (β := β) (E := E) (f := p.x)
    (p.continued _ (mem_of_mem_nhds p.near)).inside (p.continuous.continuousAt p.near)

/-- The active frequencies of a template vary continuously at the
nominal multipliers, with each phase carrying its own number of modes. -/
theorem active_near {r : Fin 4} {W : Set (Rates r)}
    (h : W ∈ 𝓝 (active (Profile.nominal a f g r))) :
    ∀ᶠ x in 𝓝 (fun _ => 1), active (Profile.template a f g r x) ∈ W := by
  rw [← placement_active] at h
  have hc := (continuous_activeFreq (placement r)).comp (Profile.continuous_template a f g r)
  filter_upwards [hc.continuousAt.preimage_mem_nhds h] with x hx
  rw [← placement_active]
  exact hx


theorem bounds : ∃ d D : ℝ, Bounds P d D := by
  choose U' m v ρ R _ hm hv hρ hR hw using fun r => (P r).windows_near
  have small {z : ℝ} (hz : 0 < z) : ∀ᶠ d : ℝ in 𝓝[>] 0, d ≤ z :=
    ((gt_mem_nhds hz).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  have lows : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ r,
      d ≤ (P r).μ ∧ d ≤ m r ∧ d ≤ v r ∧ d ≤ ρ r ∧ d ≤ R r :=
    eventually_all.mpr fun r => (small (P r).rate).and
      ((small (hm r)).and ((small (hv r)).and ((small (hρ r)).and (small (hR r)))))
  have highs : ∀ᶠ D : ℝ in atTop, ∀ r,
      U' r ≤ D ∧ (P r).C ≤ D ∧ (P r).K ≤ D :=
    eventually_all.mpr fun _ => (eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and (eventually_ge_atTop _))
  obtain ⟨d,hd,hd',hl⟩ := (eventually_mem_nhdsWithin.and ((small zero_lt_one).and lows)).exists
  obtain ⟨D,hD,hu⟩ := ((eventually_ge_atTop 1).and highs).exists
  have hd0 : 0 < d := hd
  refine ⟨d,D,hd0,hd',hD,fun r => (hl r).1,fun r => (hu r).2.1,fun r => (hu r).2.2,?_⟩
  intro r
  obtain ⟨_,hm',hv',hρ',hR'⟩ := hl r
  have hwin := active_near (a := a) (f := f) (g := g) (r := r)
    (W := {h | (P r).b.Windows (Cut.params β E h) ((P r).x h)
      (U' r) (m r) (v r) (ρ r) (R r)}) (hw r)
  filter_upwards [template_mem P r, hwin] with x hx hx'
  refine ⟨hx, ?_⟩
  exact Cut.Windows.mono hx' (hu r).1 hd0.le hm' hv' hρ' hR'

end Kirchhoff.Cascade.CutAssembly
