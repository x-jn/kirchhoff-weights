module

public import Unified.BootstrapObserved
public import Unified.RestoreRoles
public import Unified.RestoreChain

@[expose] public section

/-!
# From the physical step equations to observations of a path

The missing low velocity is recovered with its sign. The common
energy of a middle therefore determines the parameters in either
reading, including at the final node where there is no next step.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.Equations

open Cascade Cascade.EdgeTypes Damping.Arcs
open Bootstrap (Observed EdgeDrift pureWeight)

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {a R β α E F K T : ℝ} {ω δ : Label → ℝ} {ε : ℕ → ℝ} {z : c.Path} {r : Run}
    {U : ℕ → ℝ}
    (q : c.Equations a R β ω δ z r)
    (h : c.Launched a R β ω δ ε z r) (ht : c.Stopped a R ω ε r)
    (hw : Schedule a R U c.short c.long) (hω : ∀ l ∈ support M, 0 < ω l)
    (hε : |ε 0| = 1) (hm : 0 ≤ c.margin β z 0)

include q h ht hw hω hε hm

theorem valid_reading {s : ℕ} (hs : s ≤ c.N) :
    |ε s| = 1 ∧ 0 ≤ c.margin β z s := by
  cases s with
  | zero => exact ⟨hε,hm⟩
  | succ s =>
    exact ⟨(ht.arrival hw.apos hw.rpos hω (s := s) hs).1,
      (q.arrival h ht hw.apos hw.rpos hω hε hm (s := s) hs).2.1.le⟩

theorem observed (h₀ : z.2.2 0 = E) (hsmall : c.Small α z)
    (hc : ∀ s < c.N, 0 ≤ c.cost a R δ r s ∧
      c.cost a R δ r s ≤ F * radius a R U c.short c.long c.out s) :
    Observed Label (c.parameters β ε z) a R α β E F U c.short c.long c.out := by
  refine ⟨c.cost a R δ r,hc,?_⟩
  intro e i
  refine ⟨support M,Restore.passive M e.val,Prod.fst,c.posAt β ε z (c.stamp e i),
    c.velAt β ε z (c.stamp e i),0,c.passive_small β ε q.agrees hsmall e i,?_,rfl⟩
  have ho : c.omitted (c.stamp e i) ∈ activeAt e.val := by
    rw [omitted,c.mark_stamp]
    exact low_mem _ _
  obtain ⟨hsg,hmarg⟩ := q.valid_reading h ht hw hω hε hm (c.stamp_le e i)
  have he : energy (support M) β (c.posAt β ε z (c.stamp e i))
      (c.velAt β ε z (c.stamp e i)) 0 = c.energyAt z (c.stamp e i) :=
    sectionPair_energy (active_subset e.isLt ho) hsg hmarg (fun _ _ => rfl)
  rw [he,c.energyAt_eq z (c.stamp_le e i),energyUpdate_unique h₀ q.account]
  rfl

/-- The parameter comparison uses the passive set of the source
edge at both ends. An intervening change of role is not included. -/
theorem edge_drift (hd : ∀ s < c.N, r.D s ≤ T)
    (hb : ∀ s < c.N, ∃ w : Label → ℝ,
      Bounded (support M) β K (r.D s) (radius a R U c.short c.long c.out s)
        w (fun l => ω l / c.unit a R s) (c.drag a R δ s) (r.x s) (r.v s) ∧
      ∀ l ∈ Restore.passive M (c.owner s), |ω l / c.unit a R s| ≤
        K * radius a R U c.short c.long c.out s * w l) :
    EdgeDrift (c.parameters β ε z) (pureWeight c.m a R U c.short c.long c.out)
      ((K^2+driftFactor K)*T) := by
  intro e i j hij
  let s := c.stamp e i
  have hs : s < c.N := (c.stamp_lt hij).trans_le (c.strict.monotone e.isLt)
  obtain ⟨w,hb',hρ⟩ := hb s hs
  rw [c.owner_eq (c.stamp_mem e i).1 (c.stamp_lt hij)] at hρ
  have htime : r.D s ∈ Set.Icc 0 (r.D s) := ⟨hb'.time,le_rfl⟩
  have h₀ := c.parameter_eq_of_pairs (z := z) (β := β) (ε := ε)
    (x := r.x s) (v := r.v s) (t := 0) e i rfl (h s hs).2
  have h₁ := c.parameter_eq_of_pairs (z := z) (β := β) (ε := ε)
    (x := r.x s) (v := r.v s) (t := r.D s) e j (c.stamp_succ e hij)
    (q.arrival h ht hw.apos hw.rpos hω hε hm hs).2.2
  rw [h₀,h₁]
  have hk := hb'.control.pos
  have hfactor : 0 ≤ K^2 + driftFactor K := by
    have hk' := hb'.toWindow.pos
    unfold driftFactor
    positivity
  exact (Bootstrap.local_cost hb' Finset.sdiff_subset hρ htime).2.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd s hs) hfactor) hb'.scale)

end Kirchhoff.Unified.Stage.Restore.Clock.Equations
