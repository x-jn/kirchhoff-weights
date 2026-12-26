module

public import Unified.ForecastBounds
public import Unified.ForecastOmitted
public import Unified.StagePassiveFuture

@[expose] public section

/-!
# The passive comparison on the appended edge

The prediction is in physical coordinates. Its actual maps are
conjugated to the Euclidean plane, with the full damping factor
included. The comparison below only needs the one-step estimate
against the trial transfer on the new edge.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade Cascade.Directions Stage Damping.Waits Finset
open Weights.Old (norm_asPair_symm)

variable {ι : Type*} {b : Scale ι} {P Q : Parameter → Orbit ι} {s : State ι}
    {A W B n c j : ℕ} {i : ι} {x : ℕ → Plane} {q₀ : Parameter}
    {D r V η : ℝ} {ε : ι → ℝ}

def onEdge (b : Scale ι) (P Q : Parameter → Orbit ι) (s : State ι)
    (n : ℕ) (i : ι) (c : ℕ) (x : ℕ → Plane) (j : ℕ) : Plane :=
  if j < c then x j else asPair.symm ((trajectory b P Q s n (j-c)).z i)

def onEdgeMap (b : Scale ι) (P Q : Parameter → Orbit ι) (s : State ι)
    (n : ℕ) (i : ι) (c j : ℕ) : Op :=
  ofPairOp (advance (b.ρ i) (b.tilt i)
    (orbitAt (fun y => (P y).period) (fun y => (Q y).period)
      (params b P Q s n) n (j-c)))

theorem onEdge_before (hc : x c = asPair.symm (s.z i)) (hj : j ≤ c)
    (b : Scale ι) (P Q : Parameter → Orbit ι) (n : ℕ) :
    onEdge b P Q s n i c x j = x j := by
  rcases hj.eq_or_lt with rfl | h
  · rw [onEdge,ite_eq_right (lt_irrefl _),Nat.sub_self,trajectory_zero,hc]
  · exact ite_eq_left h

theorem onEdge_step (hi : i ∈ b.old) (hj : c ≤ j) (P Q : Parameter → Orbit ι)
    (s : State ι) (n : ℕ) (x : ℕ → Plane) :
    onEdge b P Q s n i c x (j+1) = onEdgeMap b P Q s n i c j (onEdge b P Q s n i c x j) := by
  rw [onEdge,ite_eq_right (by omega),onEdge,ite_eq_right (not_lt.mpr hj),
    onEdgeMap,ofPairOp_apply,ContinuousLinearEquiv.apply_symm_apply,
    show j+1-c = j-c+1 by omega,trajectory_old hi]

theorem Prediction.onEdge_size (h : Prediction b P Q s A W B q₀ D r V η ε)
    (hn : n ∈ Icc A (A+W)) (hi : i ∈ b.old) (hj : c ≤ j) (hj' : j-c ≤ n+1+B)
    (x : ℕ → Plane) : ‖onEdge b P Q s n i c x j‖ ≤ ε i ^ 3 := by
  rw [onEdge,ite_eq_right (not_lt.mpr hj),norm_asPair_symm]
  exact h.pairs _ hn _ hj' _ hi

section

variable {a R α μ : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ} {K M N f : ℕ}
    {q : Passive.Constants} {T : ℕ → Op} {d : ℕ → ℝ}
    {b : Scale Label} {P Q : Parameter → Orbit Label} {s : State Label} {i : Label}

theorem Prediction.newComparison (h : Prediction b P Q s (incoming S H M) W
    (incoming S H (M+1)) q₀ D r V η (sizes α S))
    (hp : Allowed S H W p) (hi : i ∈ b.old) (hN : N ≤ middle S H p (M+1))
    (hq : 1 ≤ q.P) (x : ℕ → Plane)
    (hdiff : ∀ j ∈ Ico (middle S H p M) N,
      ‖Passive.physical T d j - onEdgeMap b P Q s (p M) i (middle S H p M) j‖ ≤
        q.L * Damping.Waits.freq R a i.1 * err U R a (M/4) *
          envelope q.envelopeA q.envelopeB μ f (weight a R α U S H p K M) j) :
    Passive.NewComparison q a R α μ U S H p K M i.1 N T d
      (onEdge b P Q s (p M) i (middle S H p M) x) := by
  refine ⟨onEdgeMap b P Q s (p M) i (middle S H p M), f,
    fun j hj => onEdge_step hi (mem_Ico.mp hj).1 P Q s (p M) x,?_,hdiff⟩
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
  rw [middle_succ,edgeSteps] at hN
  exact (h.onEdge_size (mem_Icc.mpr (hp M)) hi hj (by omega) x).trans
    (le_mul_of_one_le_left (pow_nonneg (cutoff_pos ..).le _) hq)

end
end Kirchhoff.Unified.Forecast
