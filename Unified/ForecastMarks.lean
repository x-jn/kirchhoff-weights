module

public import Unified.ForecastScale
public import Unified.ForecastClock

@[expose] public section

/-!
# From the two marked orbits to a pair of guides

The orbits are supplied in their respective generation clocks.
Regularity in the current edge clock and the charge bound at each
mark follow here from the original arc estimates and the modal box.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade Stage Damping.Waits Set
open Weights.Old (Period)
open Damping.Arcs

variable {a R β B F C D L J : ℝ} {U S H : ℕ → ℝ} {M m K : ℕ}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {P : Parameter → Orbit Label} {Q : Set Parameter}

/-- Reference data on the original, unscaled marked section. -/
structure Marked (P : Parameter → Orbit Label) (Q : Set Parameter) (m : ℕ) (J L : ℝ) :
    Prop where
  support : ∀ x ∈ Q, (P x).active = supportAt m
  low : ∀ x ∈ Q, (P x).low = Restore.low m
  regular : ∀ x ∈ Q, (P x).Regular J
  move : ∀ x ∈ Q, ∀ y ∈ Q, Period.Close (P x).period (P y).period (L * ‖x-y‖)

/-- Before normalization of the time interval it suffices to compare
durations and the two coefficients up to the shorter time. -/
theorem marked (hs : ∀ x ∈ Q, (P x).active = supportAt m)
    (hl : ∀ x ∈ Q, (P x).low = Restore.low m)
    (hr : ∀ x ∈ Q, (P x).Regular J)
    (ht : ∀ x ∈ Q, ∀ y ∈ Q, |(P x).duration - (P y).duration| ≤ L * ‖x-y‖)
    (hc : ∀ x ∈ Q, ∀ y ∈ Q, ∀ t ∈ Icc 0 (min (P x).duration (P y).duration),
      |(P x).coeff t - (P y).coeff t| ≤ L * ‖x-y‖) :
    Marked P Q m J ((1+J)*L) := by
  refine ⟨hs,hl,hr,?_⟩
  intro x hx y hy
  have h := (hr x hx).control
  have h' := (hr y hy).control
  rw [mul_assoc]
  exact Period.Close.of_physical h.time h'.time h.pos.le
    (fun _ ht _ hu => h.increment ht hu) (fun _ ht _ hu => h'.increment ht hu)
    (ht x hx y hy) (hc x hx y hy)

theorem support_mem {i : Label} (hm : m = M ∨ m = M+1) (hi : i ∈ supportAt m) :
    i ∈ activeAt M := by
  rcases hm with rfl | rfl
  · exact Finset.mem_union_left _ hi
  · exact Finset.mem_union_right _ hi

theorem Marked.guide (hp : Marked P Q m J L) (h : EdgeBox a R β B F C U S H ω γ M)
    (ha : a ≤ J) (hD : J^2 ≤ D) (hm : m = M ∨ m = M+1) (K : ℕ) :
    Guide (edge a R β ω γ K M) (inClock a M m P) Q D (err U R a (M/4)) (J*L) := by
  have hJ := h.schedule.growth.le.trans ha
  have hχ := speed_bound ha h.schedule.growth hm
  have hχ' := hχ.pos hJ
  refine ⟨fun x hx => (hp.regular x hx).readAt hχ hD,?_,?_,?_⟩
  · intro x hx y hy
    rw [inClock,inClock,Orbit.period_readAt _ hχ',Orbit.period_readAt _ hχ',mul_assoc]
    exact (hp.move x hx y hy).readAt hJ hχ
  · intro x hx i hi
    change i ∈ (P x).active at hi
    rw [hp.support x hx] at hi
    have hi' := support_mem hm hi
    exact edge_drag h (Restore.active_subset (Nat.lt_succ_self M) hi') (h.near i hi') K
  · intro x hx
    change Disjoint (P x).active (oldLabels K M)
    rw [hp.support x hx]
    exact mark_disjoint K M hm

end Kirchhoff.Unified.Forecast
