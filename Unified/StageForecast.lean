module

public import Unified.StagePassiveBox
public import Unified.ForecastCenter

@[expose] public section

/-!
# Restricting the model to the clock of an external coordinate

The model used by the passive inversion is a clipped reading of a
finite array. At each actual clock value in the slot this coincides
with the old prefix followed by the predicted damped trace.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.Directions Damping.Waits Finset

variable {a R α μ : ℝ} {V S H : ℕ → ℝ} {p : ℕ → ℕ}
    {K W M N l f : ℕ} {T : ℕ → Op} {d : ℕ → ℝ}
    {q : Passive.Constants} {x y : ℕ → Plane}

theorem Passive.NewComparison.congr (h : Passive.NewComparison q a R α μ V S H p K M l N T d x)
    (he : ∀ j, middle S H p M ≤ j → j ≤ N → x j = y j) :
    Passive.NewComparison q a R α μ V S H p K M l N T d y := by
  obtain ⟨U,c,hx,hsize,hd⟩ := h
  refine ⟨U,c,?_,?_,hd⟩
  · intro j hj
    obtain ⟨hl,hr⟩ := mem_Ico.mp hj
    rw [← he (j+1) (Nat.le_succ_of_le hl) hr,← he j hl hr.le]
    exact hx j hj
  · intro j hj
    rw [← he j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2.le]
    exact hsize j hj

namespace Restore.Clock

variable {σ : Type} {n : ℕ} [NeZero n] (c : Clock σ n (M+1))
    (g : Forecast.Start) (X : Label → ℕ → Pair)

theorem model_at (b : c.Slot) {j : ℕ} (hj : j ≤ c.N)
    (hs : if b.future then b.inner ≤ j else j ≤ b.inner) :
    b.model (g.centerZ c X b) j = Forecast.onEdge g.b g.P g.Q g.z (c.out M) (c.slotLabel b)
      (c.center M) (fun k => asPair.symm (X (c.slotLabel b) k)) j := by
  obtain ⟨u,rfl⟩ := b.index_surjective hj hs
  rw [Passive.Slot.model,b.localTime_index]
  exact g.centerZ_plane c X b u

theorem model_prefix (b : c.Slot) (hi : c.slotLabel b ∈ g.b.old)
    (hx : X (c.slotLabel b) (c.center M) = g.t.z (c.slotLabel b))
    {j : ℕ} (hj : j ≤ c.center M)
    (hs : if b.future then b.inner ≤ j else j ≤ b.inner) :
    b.model (g.centerZ c X b) j = asPair.symm (X (c.slotLabel b) j) := by
  rw [c.model_at g X b (hj.trans (c.strict.monotone (Nat.le_succ M))) hs]
  refine Forecast.onEdge_before ?_ hj g.b g.P g.Q (c.out M)
  change asPair.symm (X (c.slotLabel b) (c.center M)) =
    asPair.symm (if c.slotLabel b ∈ g.b.old then g.t.z (c.slotLabel b) else 0)
  rw [ite_eq_left hi,hx]

theorem model_new {D r v η : ℝ} {q₀ : Forecast.Parameter}
    (hp : Forecast.Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) q₀ D r v η (Forecast.sizes α c.short))
    (hw : Allowed c.short c.long W c.out) (hq : 1 ≤ q.P)
    (hI : g.b.old = Forecast.oldLabels K M)
    (b : c.Slot) (hb : b.future = true)
    (hi : (c.slotLabel b).1 + K + 3 ≤ M/4)
    (hd : ∀ j ∈ Ico (c.center M) c.N,
      ‖Passive.physical T d j - Forecast.onEdgeMap g.b g.P g.Q g.z (c.out M)
        (c.slotLabel b) (c.center M) j‖ ≤
        q.L * Damping.Waits.freq R a (c.slotLabel b).1 * err V R a (M/4) *
          envelope q.envelopeA q.envelopeB μ f (c.trialWeight a R α V K) j) :
    Passive.NewComparison q a R α μ V c.short c.long c.out K M (c.slotLabel b).1 c.N T d
      (b.model (g.centerZ c X b)) := by
  have hl : c.slotLabel b ∈ Forecast.oldLabels K M := Forecast.mem_old.mpr hi
  have hold : c.slotLabel b ∈ g.b.old := hI.symm ▸ hl
  have hle : b.inner ≤ c.center M := by
    rw [c.future_inner b hb]
    have := Forecast.old_before hl
    exact c.strict.monotone (by omega)
  refine (hp.newComparison hw hold (le_refl c.N) hq
    (fun k => asPair.symm (X (c.slotLabel b) k)) hd).congr ?_
  intro j hj hj'
  exact (c.model_at g X b hj' (by rw [ite_eq_left hb]; exact hle.trans hj)).symm

end Restore.Clock
end Kirchhoff.Unified.Stage
