module

public import Unified.StagePeriodic
public import Unified.StageReturn
public import Unified.StageNewReading
public import Unified.StageNewInput
public import Unified.StageOldData

@[expose] public section

/-!
# Simultaneous control on the appended edge

The two sources of error are charged separately. The far return
uses the actual shift in the passive parameters and the same mark
as the forecast. The flight and its neighboring steps are paid for
by the exponential term alone.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions Damping.Arcs Damping.Waits Finset
open Damping.Transfer.Modal (relative decay cost_active)
open Damping.Sparse (runTrace)
open Loss (Leading modelGap markError)
open Bootstrap (ShiftReady)

variable {σ : Type} {p M K s f : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {g : Forecast.Start} {X : Label → ℕ → Pair}
    {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Pair}
    {a R α μ β m E H T ν w C P η A L : ℝ}
    {V ε τ loss : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {κ : Loss.Compact} {q : Loss.Input}
    {t : (c.forecastBox g X φ a R α μ κ.leading q.J E V K loss).box}
    {y : Run} {x : Loss.New M}
    (h : c.Sample g a R K (runTrace c β ω γ y) s x)
    (hl : c.Launched a R β ω (dragOf β ω γ) ε t.val y)
    (hr : Ready a R α V c.short c.long K)
    (hμ : 0 < μ) (h₀ : Leading κ C P η)
    (hD : C * (q.J + P + (κ.radius a μ + 1)) ≤ q.D)

include h hl hr hμ h₀ hD

theorem Sample.forecast_start :
    ∀ i ∈ x.b.old, ‖(x.x i 0,x.v i 0)-x.s.z i‖ ≤
      Stage.envelope κ.A q.D μ f (c.trialWeight a R α V K) s := by
  intro i hi
  have hw : 0 ≤ c.trialWeight a R α V K s := (hr.weight_pos ..).le
  have he := h₀.bound (f := f) (j := s) hr.apos hμ hw hD
  refine (h.starts (t := t) hl (subset_union_left hi)).2.trans
    ((mul_le_of_le_one_left hw ?_).trans he.2.2.1)
  exact Real.sqrt_le_one.mpr (cutoff_le_one hr.toSchedule hr.alpha _)

theorem Sample.far
    (hbf : Forecast.EdgeBox a R β A L H V c.short c.long ω γ M)
    (hx : Models (c := c) (c.forecastBox g X φ a R α μ κ.leading q.J E V K loss)
      (g.samples c X E loss) α K)
    (hq : ∀ l, 2*cutoff α c.short l ^ ((1:ℝ)/4) ≤ 1)
    (hd : ShiftReady a R α β V c.short c.long)
    (hε : |ε s| = 1) (hm : 0 ≤ c.margin β t.val s) (hm' : 0 < m)
    (hC : Loss.New.ReturnGains H T m ν 1 C)
    (hp : Bounded (Restore.support (M+1)) β H T (err V R a (M/4)) (arcWeight a R M)
      (relative a R (M/4) ω) (decay a R β (M/4) ω γ) (y.x s) (y.v s))
    (hh : Hit T (τ s) w (ε (s+1)) ν (relative a R (M/4) ω (c.omitted (s+1)))
      (y.x s (c.omitted (s+1))) (y.v s (c.omitted (s+1))) (y.D s))
    (b : c.Periodic g φ a R μ H T m ν w P ω ε τ f s) :
    x.Difference (Stage.envelope κ.A q.D μ f (c.trialWeight a R α V K) s) := by
  let W := c.trialWeight a R α V K
  let z := markError κ q a μ P f W s
  have hw : 0 ≤ W s := (hr.weight_pos ..).le
  obtain ⟨h₁,h₂,_,h₃⟩ := h₀.bound (f := f) (j := s) hr.apos hμ hw hD
  have hb : g.b.β = β := by rw [h.scale]; rfl
  have hb' : x.b.β = β := by rw [h.data,hb]
  have ho : g.b.old = Forecast.oldLabels K M := by rw [h.scale]; rfl
  have hA : passive (M+1) M ∪ activeAt M = Restore.support (M+1) :=
    passive_union (⟨M,Nat.lt_succ_self M⟩ : Fin (M+1))
  have hpos : x.x = y.x s := h.position
  have hvel : x.v = y.v s := h.velocity
  have htime : x.D = y.D s := h.time
  have horb : x.p = c.forecastOrbit g s := h.orbit
  have hmodes : activeAt M ∪ x.b.old ∪ x.J = Restore.support (M+1) := h.modes.trans h.support
  have hn := (mem_Ico.mp h.edge).2
  have hk := c.omitted_support hn
  rw [c.owner_eq (mem_Ico.mp h.edge).1 hn] at hk
  have hstart := Launched.marked (t := t) hl hn
  have hxy : x.x (c.omitted s) 0 = 0 := by rw [hpos]; exact congrArg Prod.fst hstart
  have hv : m ≤ |x.v (c.omitted s) 0 + b.u (c.omitted s) 0| := by
    have hv₀ : y.v s (c.omitted s) 0 = ε s * Real.sqrt (c.margin β t.val s) :=
      congrArg Prod.snd hstart
    rw [hvel,← one_mul |y.v s (c.omitted s) 0 + b.u (c.omitted s) 0|,← hε,← abs_mul]
    refine le_trans ?_ (le_abs_self _)
    rw [mul_add,hv₀,← mul_assoc,← sq,← sq_abs,hε,one_pow,one_mul]
    exact b.speed.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hw' : err V R a (M/4) ≤ W s := by
    have hh : radius a R V c.short c.long c.out s ≤ W s :=
      Damping.Extension.radius_le_weight (α := α) (mem_Ico.mp h.edge).1 (delta_pos ..).le
    rwa [radius,h.node] at hh
  have hz : err V R a (M/4) ≤ z := by
    exact hw'.trans ((le_mul_of_one_le_right hw
      (le_add_of_nonneg_left (κ.radius_pos hr.apos hμ).le)).trans h₂)
  rw [← hA,← hb',← hpos,← hvel] at hp
  rw [← hpos,← hvel,← htime] at hh
  refine x.smooth_return hp b.bound sdiff_disjoint (hA.trans hmodes.symm)
    hk.1 hxy b.position hm' hv hz ?_ ?_ ?_ ?_ zero_le_one ?_ ?_ hk.2 hh ?_ ?_
    (b.reading h) hC h₃ (h.forecast_start (t := t) hl hr hμ h₀ hD)
  · intro i hi
    rw [hpos,hvel]
    refine (Launched.model_chart (t := t) hl hr h.edge q.hJ b.chart hi).trans (le_trans ?_ h₁)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((clock_le_err hr.rpos hr.growth hr.one _).trans hw')) h₀.separation)
  · rw [hA,hpos,hvel,hb',b.level,Prod.mk.eta]
    exact (Launched.model_shift (t := t) hl hr h.edge hx hq hd hε hm hb ho).trans h₂
  · intro i hi
    exact hbf.passive (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
  · intro i hi
    exact (hbf.active (active_subset (Nat.lt_succ_self M) hi) hi).trans hbf.bound
  · intro i _
    rw [sub_self,abs_zero,one_mul]
    exact (hr.errpos _).le
  · intro i hi
    have hu := hbf.drag_cost (active_subset (Nat.lt_succ_self M) hi)
    rw [cost_active hi,mul_one] at hu
    rw [one_mul,hb']
    exact hu
  · rw [horb]
    exact b.crossing
  · rw [horb]
    exact b.coeff

end Kirchhoff.Unified.Stage.Restore.Clock
