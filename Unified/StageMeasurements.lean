module

public import Unified.StageOldSample
public import Unified.StageSampleMatrix
public import Unified.StageTest
public import Unified.StageForecastEnergy
public import Unified.StageCommonSlot

@[expose] public section

/-!
# One family of stopped observations for both updates

The model on the old prefix is the previous trace, with zero
extension understood. On the last edge the model is the forecast
of the damped old modes. Energy and passive propagation use exactly
the same observations and exactly the same physical label data.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions Damping.Waits Damping.Arcs Finset
open Damping.Transfer.Modal (Trace)

variable {σ : Type} {p M K W f : ℕ} (c : Clock σ p (M+1))
    (g : Forecast.Start) {a R α μ : ℝ} {V : ℕ → ℝ} {e : ℕ → ℕ}
    {κ : Loss.Compact} {q : Loss.Input}
    {F G : Trace Label} {A U : Label → ℕ → Op} {z : HalfStay.Route} {v : Passive.Constants}

structure Measurements (κ : Loss.Compact) (q : Loss.Input) (a R α μ : ℝ)
    (V : ℕ → ℝ) (K f : ℕ) (F G : Trace Label) : Prop where
  earlier : ∀ j < c.center M, ∃ x : Loss.Old (radius a R V c.short c.long c.out j),
    c.OldSample a R V F G j x ∧
    x.Trial a R α q.L (c.trialWeight a R α V K j) (κ.radius a μ) q.J c.short ∧
    |lossLip x.H x.T x.m x.ν| ≤ q.L ∧ |durationLip x.H x.T x.m x.ν| ≤ q.L ∧
    |reducedLip x.H x.T x.m x.ν| ≤ q.L
  appended : ∀ j ∈ Ico (c.center M) c.N, ∃ x : Loss.New M,
    c.Sample g a R K F j x ∧ x.Sampling κ.U κ.T α c.short ∧
    x.Difference (Stage.envelope κ.A q.D μ f (c.trialWeight a R α V K) j)

namespace Measurements

def recentSet (K M : ℕ) : Finset ℕ :=
  ((Restore.support (M+1)).image Prod.fst).filter fun l => M/4 ≤ l+K+2

theorem recent {l : ℕ} (hl : l ∈ recentSet K M) : M/4 ≤ l+K+2 :=
  (mem_filter.mp hl).2

variable {c g} (h : c.Measurements g κ q a R α μ V K f F G)
    (u : Passive.PreparedTrial v a R α μ V c.short c.long e K W (M+1) F A z)
include h u

theorem energy : Loss.ArcData κ q a R α μ F.base F.frequency F.friction
    V c.short c.long c.out K M c.N f (recentSet K M)
    (c.traceCharge a R F) (c.centerLoss g (c.traceCharge a R G)) := by
  constructor
  · intro j hj
    obtain ⟨x,hx,ht,hL,_⟩ := h.earlier j hj
    refine ⟨x,hx.charges.1,?_,hL,ht⟩
    rw [centerLoss,Forecast.model,ite_eq_left (show j < c.center M from hj)]
    exact hx.charges.2
  · intro j hj
    obtain ⟨x,hx,hs,hd⟩ := h.appended j hj
    refine ⟨x,(hx.actual u).symm,?_,?_,?_,?_,hs,hd⟩
    · rw [centerLoss,Forecast.model,ite_eq_right (not_lt.mpr (show c.center M ≤ j from
        (mem_Ico.mp hj).1))]
      exact hx.reference.symm
    · rw [hx.old,hx.data,hx.scale,Forecast.edge]
    · intro i hi
      rw [hx.old] at hi
      exact Nat.le_of_lt_succ (mem_support.mp (Forecast.old_mem hi))
    · intro i hi
      have hi' := hx.recent hi
      exact ⟨hi'.1,mem_filter.mpr ⟨mem_image_of_mem _ (mem_support.mpr
        (Nat.lt_succ_of_le hi'.1)),hi'.2⟩⟩

variable [NeZero p] (he : c.out = Weights.Phase.outgoing c.short c.long e)
include he

theorem old_arcs (w : Passive.PreparedTrial v a R α μ V c.short c.long e K W M G U z)
    (hβ : 0 ≤ F.base) (hL : u.B ≤ q.L)
    (b : c.Slot) (hb : (c.slotLabel b).1+K+3 ≤ M/4) :
    c.OldArcs a R α q.L q.J (κ.radius a μ) V K F G A U b := by
  have ho : c.slotLabel b ∈ Forecast.oldLabels K M := Forecast.mem_old.mpr hb
  have hi := mem_support.mp (mem_sdiff.mp (Forecast.old_passive K M ho)).1
  intro j hj
  obtain ⟨x,hx,ht,_,hd,hr⟩ := h.earlier j hj
  exact hx.old_step u w he hi (u.test_label (hi.trans (Nat.lt_succ_self M)) hβ hL) ht hd hr

theorem matrix (hC : 2 * Passive.price κ.U κ.T * u.B ≤ v.L)
    (ha : v.envelopeA = κ.A) (hd : v.envelopeB = q.D)
    (b : c.Slot) (j : ℕ) (hj : j ∈ Ico (c.center M) c.N) :
    ‖Passive.physical (A (c.slotLabel b)) (c.slotExponent a R F b) j -
      Forecast.onEdgeMap g.b g.P g.Q g.z (c.out M) (c.slotLabel b) (c.center M) j‖ ≤
        v.L * Damping.Waits.freq R a (c.slotLabel b).1 * err V R a (M/4) *
          Stage.envelope v.envelopeA v.envelopeB μ f (c.trialWeight a R α V K) j := by
  obtain ⟨x,hx,hs,hδ⟩ := h.appended j hj
  rw [ha,hd]
  exact hx.discrepancy u he (mem_support.mp (c.slotLabel_mem b)) hs hδ hC

end Measurements
end Kirchhoff.Unified.Stage.Restore.Clock
