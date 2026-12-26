module

public import Unified.StageEntry
public import Unified.ForecastReadings
public import Unified.ForecastModels

@[expose] public section

/-!
# The appended launch compared with a periodic mark

The old data are retained only on the indicated label set.
The parameter in the estimate is the actual argument of the
forecasted periodic orbit at the current integer.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.Directions Damping.Arcs Damping.Waits Finset
open Weights.Inverse
open Bootstrap (ShiftReady)

variable {σ : Type} {p M K s : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {g : Forecast.Start} {X : Label → ℕ → Pair}
    {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Pair}
    {a R α μ β A J E : ℝ} {V ε loss : ℕ → ℝ} {ω δ : Label → ℝ}
    {t : (c.forecastBox g X φ a R α μ A J E V K loss).box} {r : Run}

theorem at_last (hs : s ∈ Ico (c.center M) c.N) :
    ∃ e : Fin (M+1), ∃ i : c.Time e, e.val = M ∧ c.stamp e i = s := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hs
  obtain ⟨e,i,j,rfl,hj⟩ := c.locate hu
  exact ⟨e,i,(c.owner_eq (c.stamp_mem e i).1 (c.stamp_lt hj)).symm.trans (c.owner_eq hl hu),rfl⟩

variable (h : c.Launched a R β ω δ ε t.val r)
    (hr : Ready a R α V c.short c.long K)
    (hs : s ∈ Ico (c.center M) c.N)
include h hr hs

theorem Launched.model_shift
    (hx : Models (c := c) (c.forecastBox g X φ a R α μ A J E V K loss)
      (g.samples c X E loss) α K)
    (hq : ∀ l, 2*cutoff α c.short l ^ ((1:ℝ)/4) ≤ 1)
    (hd : ShiftReady a R α β V c.short c.long)
    (hε : |ε s| = 1) (hm : 0 ≤ c.margin β t.val s)
    (hb : g.b.β = β) (ho : g.b.old = Forecast.oldLabels K M) :
    dist (parameter (support (M+1)) (passive (M+1) M) β (r.x s) (r.v s) 0)
      (g.param (c.out M) (s-c.center M)) ≤ c.trialWeight a R α V K s * (energyCap a A μ + 1) := by
  obtain ⟨e,i,he,rfl⟩ := at_last hs
  have ha : forecast (c := c) β (g.samples c X E loss) e i =
      g.param (c.out M) (c.stamp e i-c.center M) := by
    rw [forecast,Forecast.Start.samples,ite_eq_right (by omega : ¬ e.val < M),he,← hb]
    exact g.param_eq ho _ _
  have hp := hx.shift (t := t) hr hq hd (c.matches_box c.trial_anchored t)
    (fun _ _ => rfl) (fun _ _ => rfl) (C := energyCap a A μ) (fun _ => le_rfl) e i hε hm
  rw [ha,dist_comm,c.parameter_eq_of_pairs e i rfl (h _ (mem_Ico.mp hs).2).2,he] at hp
  exact hp

theorem Launched.model_chart {y u : Label → ℝ → ℝ} {b : ℝ} (hJ : 0 ≤ J)
    (hy : ∀ e : Fin (M+1), ∀ i : c.Time e, e.val = M → c.stamp e i = s →
      ∀ k : c.Axis e, ‖φ e i.val (g.param (c.out M) (s-c.center M)) k -
        (y (c.label e i k) 0,u (c.label e i k) 0)‖ ≤ b)
    {l : Label} (hl : l ∈ (activeAt M).erase (c.omitted s)) :
    deviation (r.x s) (r.v s) y u l ≤ J * c.trialWeight a R α V K s + b := by
  obtain ⟨e,i,he,rfl⟩ := at_last hs
  obtain ⟨hn,ha⟩ := mem_erase.mp hl
  have ha' : l ∈ activeAt e.val := by rw [he]; exact ha
  obtain ⟨k,rfl⟩ := c.label_covers e i ha' hn
  have hz := ((h _ (mem_Ico.mp hs).2).2 _ (c.label_mem e i k)).trans
    (c.state_active β ε (c.matches_box c.trial_anchored t) e i k)
  have ht := t.property.1 e i k
  change ‖t.val.1 e i k - g.centerY c (c.prefixValues X) φ e i k‖ ≤
    width c.m I α (c.trialScale a R α V K) e i.val k * J at ht
  rw [Forecast.Start.centerY,ite_eq_right (by omega : ¬e.val < M)] at ht
  change ‖(r.x _ (c.label e i k) 0,r.v _ (c.label e i k) 0) -
    (y (c.label e i k) 0,u (c.label e i k) 0)‖ ≤ _
  rw [hz,mul_comm J]
  have hu := dist_triangle (t.val.1 e i k)
    (φ e i.val (g.param (c.out M) (c.stamp e i-c.center M)) k)
    (y (c.label e i k) 0,u (c.label e i k) 0)
  simp only [dist_eq_norm] at hu
  refine hu.trans (add_le_add ?_ (hy e i he rfl k))
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (hr.weight_pos ..).le
      (Cascade.UniformInverse.Profile.weight_le hr.alpha.le _ _ _)) hJ)

end Kirchhoff.Unified.Stage.Restore.Clock
