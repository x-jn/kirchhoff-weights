module

public import Unified.StageChoice
public import Unified.StageReadModel
public import Unified.StageSurvey

@[expose] public section

/-!
# Both readings of every member of the signed trial set

The comparison on a long return is the only place a moving mark
enters. It is enough to know the comparison on the parameter ball
reached by the actual prediction and at the selected stay.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions Damping.Waits Damping.Arcs Finset Metric
open Damping.Sparse (runTrace)
open Damping.Transfer.Modal (Trace)
open Loss (modelGap)

variable {σ : Type} {p M W K s : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α μ β D E J H T d₀ T₀ m ν w C P η A L ξ ψ G F G' : ℝ}
    {ε τ V loss : ℕ → ℝ} {X : Label → ℕ → Pair}
    {u : Forecast.State Label} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Pair}
    {Q : Set Forecast.Parameter} {Y Z : Forecast.Parameter → Forecast.Orbit Label}
    {κ : Loss.Compact} {l : Loss.Input} {q : Passive.Constants}

local notation "g₀" => Select.candidateStart a R β ω γ K M Y Z u
local notation "model₀" => Forecast.Model a R α β E D G ξ V c.short c.long ω γ K W M Q Y Z u
local notation "box₀" => c.forecastBox g₀ X φ a R α μ κ.leading J E V K loss
local notation "cut₀" => c.center M + c.out M

omit [NeZero p] in
theorem parameter_mem (h : model₀) (hw : Allowed c.short c.long W c.out)
    (hs : s ∈ Ico (c.center M) c.N) :
    c.forecastParam g₀ s ∈ closedBall (β,E) ξ := by
  have hu : s < middle c.short c.long c.out (M+1) := (mem_Ico.mp hs).2
  rw [middle_succ,edgeSteps] at hu
  have ht : s-c.center M ≤ c.out M+1+incoming c.short c.long (M+1) := by
    unfold center
    omega
  rw [mem_closedBall,dist_eq_norm]
  exact h.2.2.2.1.paths.near _ (mem_Icc.mpr (hw M)) _ ht

theorem survey_of_passage {G₀ : Trace Label} {L₀ B₀ c₀ A₀ Z₀ : ℝ}
    (hp : Loss.Primary κ a H T m ν D P η C)
    (hq : Loss.Secondary κ l q a H T m ν P C μ J L₀ B₀ G' c₀ A₀ Z₀ K)
    (hr : Passive.Uniform q a R α μ V c.short c.long K W)
    (hm : 0 < m) (hD : ceiling H ≤ D) (hT : T ≤ D)
    (hshift : Bootstrap.ShiftReady a R α β V c.short c.long)
    (h : model₀)
    (hy : Forecast.Marked Y Q M F F) (hz : Forecast.Marked Z Q (M+1) F F)
    (hQ : closedBall (β,E) ξ ⊆ Q)
    (hw : Allowed c.short c.long W c.out)
    (hx : Models (c := c) box₀ ((g₀).samples c X E loss) α K)
    (hprevious : c.EarlierShot a R α μ β E d₀ T₀ H T w ν ω γ V 1 τ X loss G₀)
    {r : (box₀).box → Run}
    (ha : c.Passage a R β ω (dragOf β ω γ) 1 (fun _ => T) τ (fun _ => w) (fun _ => ν)
      (fun t : (box₀).box => t.val) r)
    (hv : ∀ t, (runTrace c β ω γ (r t)).Valid a R A L H T ψ V c.short c.long c.out c.N)
    (hmargin : ∀ t : (box₀).box, ∀ j ≤ c.N, m^2 ≤ c.margin β t.val j)
    (hfar : ∀ j ∈ Ico (c.center M) c.N, Gate T (τ j) w 1 ν →
      Forecast.EdgeBox a R β A L H V c.short c.long ω γ M →
      c.forecastParam g₀ j ∈ closedBall (β,E) ξ → modelGap μ cut₀ j < η →
      Nonempty (c.Periodic g₀ φ a R μ H T m ν w P ω 1 τ cut₀ j)) :
    ∀ t : (box₀).box, c.Measurements g₀ κ l a R α μ V K cut₀ (runTrace c β ω γ (r t)) G₀ := by
  have hJ : J = l.J := (hq.chart.trans hq.active).symm
  subst J
  intro t
  refine survey (t := t) hprevious (hv t) (ha.launch t) (ha.stop t) hr.damping.toReady
    hr.positive hp.leading hq.rate hp.gains hm h.2.2.2.1 hw h.1 rfl hp.growth
    hp.amplitude hp.duration hD hp.scaled hT hx hr.quarter hshift
    (fun _ _ => by simp) (fun j hj => hmargin t j hj.le) (ha.hit t) ?_ ?_
    hq.scale hq.loss hq.length hq.transfer
  · intro j hj
    exact forecast_regular_of_model h hy hz
      (fun _ hu => hQ (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hu))) hw hj
  · intro j hj
    exact hfar j hj (ha.hit t j (mem_Ico.mp hj).2).toGate (new_edge_box (hv t) hj)
      (parameter_mem h hw hj)

end Kirchhoff.Unified.Stage.Restore.Clock
