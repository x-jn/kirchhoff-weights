module

public import Unified.StageRunData
public import Unified.StageReturnStep
public import Unified.StageNewRun

@[expose] public section

/-!
# Every measured loss and matrix on the appended interval

This statement works pointwise on the whole signed trial set.
The mark hypothesis is used only when the exponential discrepancy
is below the prescribed threshold.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions Damping.Arcs Damping.Waits Finset
open Damping.Transfer.Modal (relative)
open Damping.Sparse (runTrace)
open Loss (Leading modelGap)
open Bootstrap (ShiftReady)
open Forecast (Prediction sizes Data)

variable {σ : Type} {p M K W s f : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {g : Forecast.Start} {X : Label → ℕ → Pair}
    {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Pair}
    {a R α μ β m E H T ν w C P η A L D r d ξ ψ : ℝ}
    {V ε τ loss : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {κ : Loss.Compact} {q : Loss.Input} {q₀ : Forecast.Parameter}
    {t : (c.forecastBox g X φ a R α μ κ.leading q.J E V K loss).box}
    {y : Run}

theorem appended_reading
    (v : (runTrace c β ω γ y).Valid a R A L H T ψ V c.short c.long c.out c.N)
    (hl : c.Launched a R β ω (dragOf β ω γ) ε t.val y)
    (ht : c.Stopped a R ω ε y)
    (hr : Ready a R α V c.short c.long K)
    (hμ : 0 < μ) (h₀ : Leading κ C P η)
    (hD : C * (q.J + P + (κ.radius a μ + 1)) ≤ q.D)
    (hC : Loss.New.ReturnGains H T m ν 1 C) (hm' : 0 < m)
    (hp : Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) q₀ D r d ξ (sizes α c.short))
    (hw : Allowed c.short c.long W c.out) (hdata : Data g.b D r (sizes α c.short))
    (hb : g.b = Forecast.edge a R β ω γ K M)
    (ha : a ≤ 6*κ.U) (hu : D ≤ κ.U^2) (hT : D ≤ κ.T) (hc : ceiling H ≤ D)
    (hf : factor D D * H ≤ κ.U) (hstop : T ≤ D)
    (hx : Models (c := c) (c.forecastBox g X φ a R α μ κ.leading q.J E V K loss)
      (g.samples c X E loss) α K)
    (hq : ∀ l, 2*cutoff α c.short l ^ ((1:ℝ)/4) ≤ 1)
    (hd : ShiftReady a R α β V c.short c.long)
    (hs : s ∈ Ico (c.center M) c.N)
    (hε : |ε s| = 1) (hm : 0 ≤ c.margin β t.val s)
    (hh : Hit T (τ s) w (ε (s+1)) ν (ω (c.omitted (s+1)) / c.unit a R s)
      (y.x s (c.omitted (s+1))) (y.v s (c.omitted (s+1))) (y.D s))
    (hreg : (c.forecastOrbit g s).Regular D ∧ (c.forecastOrbit g s).active ⊆ activeAt M)
    (hfar : modelGap μ f s < η → Nonempty (c.Periodic g φ a R μ H T m ν w P ω ε τ f s)) :
    ∃ x : Loss.New M, c.Sample g a R K (runTrace c β ω γ y) s x ∧
      x.Sampling κ.U κ.T α c.short ∧
      x.Difference (Stage.envelope κ.A q.D μ f (c.trialWeight a R α V K) s) := by
  have hbf := new_edge_box v hs
  obtain ⟨x,h,he⟩ := hl.sample ht hbf.pos hb hs hreg.1 hreg.2
  have hy := new_window v hs hh.mem
  have hsize := h.sampling (t := t) hl hp hw hdata he hu hT hc hf hy (hh.mem.2.trans hstop)
  refine ⟨x,h,hsize,?_⟩
  rcases lt_or_ge (modelGap μ f s) η with hu₀|hu₀
  · obtain ⟨b⟩ := hfar hu₀
    rw [unit,h.node] at hh
    exact h.far (t := t) hl hr hμ h₀ hD hbf hx hq hd hε hm hm' hC
      (new_window v hs (Set.right_mem_Icc.mpr (hh.mem.1.trans hh.mem.2))) hh b
  obtain ⟨hu₁,hu₂⟩ := h₀.near (q := q)
    (show 0 ≤ c.trialWeight a R α V K s from (hr.weight_pos ..).le) hu₀
  refine x.on_flight hsize (x.rates hr (expanded_parameters (c := c) hbf) ?_ ?_
    (fun _ hi => (h.recent hi).1) ha) hu₁ hu₂ (h.forecast_start (t := t) hl hr hμ h₀ hD)
  · rw [h.old,h.data,hb,Forecast.edge]
  · intro i hi
    rw [h.old] at hi
    exact Nat.le_of_lt_succ (mem_support.mp (Forecast.old_mem hi))

end Kirchhoff.Unified.Stage.Restore.Clock
