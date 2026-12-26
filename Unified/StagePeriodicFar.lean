module

public import Unified.StagePeriodicFrame
public import Unified.StagePeriodicSwitch
public import Unified.StagePeriodicScale
public import Kirchhoff.Cascade.EdgeSigns

@[expose] public section

/-!
# A physical periodic comparison away from the flight

There is only one choice of endpoint mark on a return. The side
determines its phase, its two physical frequencies and its sign.
The actual gate is used also at the last return of the box.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Factors Cascade.EdgeTypes Forecast.Native Damping.Arcs Finset Metric
open Cascade.MarkTemplates (Key Return)
open Weights.CutReference (MovingMarks)
open Damping.Transfer.Modal (relative)
open Loss (modelGap)

variable {p M K s : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → ℝ × ℝ}
    {a R f g β E ρ μ H T m ν w C A L : ℝ} {ω : Label → ℝ} {τ : ℕ → ℝ}
    {B : Fin 4 → Return} {V : Set Key} {y : Key → Pair} {T₀ : Key → ℝ}
    {u : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {γ : ℝ → ℝ} {b : Forecast.State Label} {U : ℕ → ℝ}

local notation "A₀" => Forecast.Native.physical u a f g ω R
local notation "G" => Select.candidateStart a R β ω γ K M (A₀ M) (A₀ (M+1)) b
local notation "q₀" => c.forecastParam G s
local notation "key₀" n => vertex a f g (Fin.ofNat 4 n)
local notation "point₀" n => (q₀,pairRates ω R a n)
local notation "flight₀" => c.center M + c.out M

theorem far_periodic
    (hp : Patches u a f g ρ)
    (hf : 0 < f) (hfg : f < g)
    (hquad : Select.actualQuad a f g ω R M ∈ closedBall (1 : Profile.Quad) ρ)
    (hbox : Forecast.EdgeBox a R β A L H U c.short c.long ω γ M)
    (hsign : ∀ j d, signs P j d 0 = 1)
    (hpar : ∀ j, ∀ q ∈ region a f g β E ρ j, 1 ≤ H*q.1.1 ∧ q.1.1 ≤ H ∧ q.1.2 ≤ H)
    (hvel : ∀ j, ∀ q ∈ region a f g β E ρ j, m ≤ (u.state (vertex a f g j) q).2 0)
    (hν : 3*ν ≤ L⁻¹*m)
    (hwidth : ceiling H * activeSpeed (ceiling H) T * w ≤ ν)
    (hs : s ∈ Ico (c.center M) c.N)
    (hgate : Gate T (τ s) w 1 ν)
    (hgap : modelGap μ flight₀ s < 1)
    (hq : q₀ ∈ closedBall (β,E) ρ)
    {d : Bool} (hn : c.mark s = M+d.toNat)
    (ht : |u.period (key₀ (M+d.toNat)) (point₀ (M+d.toNat)) /
      Forecast.speed a M (M+d.toNat) - τ s| < w)
    (hx : ∀ e : Fin (M+1), ∀ i : c.Time e, e.val = M → c.stamp e i = s →
      ∀ k : c.Axis e, ‖φ e i.val q₀ k - initial (M+d.toNat)
        (Modal.reflectPairs (markSign (signs P) (atIndex p (tags (signs P)) M) d)
          (u.state (key₀ (M+d.toNat)) (point₀ (M+d.toNat)))) (c.label e i k)‖ ≤
          C * (modelGap μ flight₀ s + (Damping.Waits.freq R a (M/4))⁻¹)) :
    Nonempty (c.Periodic G φ a R μ H T m ν w C ω 1 τ flight₀ s) := by
  let n := M+d.toNat
  have hclock := hbox.schedule
  have hmem := physical_point hclock.apos hf hfg hclock.rpos hquad d hq
  have hmark := (hp _).mark _ hmem
  obtain ⟨hk,hb,he⟩ := hpar _ _ hmem
  have hlow := hvel _ _ hmem
  have hchoice : n = M ∨ n = M+1 := by cases d <;> simp [n]
  have hrate := low_derivative hbox hchoice
  have hspeed := hν.trans (mul_le_mul_of_nonneg_left hlow
      (inv_nonneg.mpr (zero_le_one.trans hbox.dual)))
  have h₀ : 0 < T := by linarith only [hgate.left,hgate.right,hgate.width]
  have hperiod := forecast_switch (F := A₀) (t := b) (a := a) (R := R) (β := β) (K := K)
    (ω := ω) (γ := γ) hs hgap
  change c.forecastOrbit G s = Forecast.inClock a M (c.mark s) (A₀ (c.mark s)) q₀ at hperiod
  rw [hn] at hperiod
  refine periodic_of_mark hclock.apos hchoice
    (markSign_unit (signs_unit P) (atIndex p (tags (signs P)) M) d)
    (markSign_first hsign _ _) hmark rfl rfl hperiod hbox.one h₀.le
    ((hp _).positive _ hmem) hb hk he
    (fun i hi => (edge_rates hbox i hi).1) (fun i hi => (edge_rates hbox i hi).2)
    ?_ ?_ hlow ?_ hgate ht hwidth hx
  · exact congrArg low hn
  · exact congrArg low ((return_mark hs hgap).2.1.trans hn)
  · exact hspeed.trans (mul_le_mul_of_nonneg_right hrate hmark.section_mem.2.1.le)

end Kirchhoff.Unified.Stage.Restore.Clock
