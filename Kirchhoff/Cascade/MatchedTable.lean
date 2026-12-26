module

public import Kirchhoff.Analysis.TrialApproximation
public import Kirchhoff.Cascade.TrialContinuity

@[expose] public section

set_option linter.concreteInstances false

/-!
# Obtaining the input to the physical limit construction

The fixed point only uses the corrected active table, the flight times
and the corresponding forward and inverse passive matrices. After taking
it we can choose a witness to each local linear equation independently.
Only the resulting corrected coordinates and stopping times enter the
continuity assumptions.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial

open Gluing Set

variable {N J : ℕ} {w : ℕ → ℕ} {β E r a α l u : ℝ} {e : Label ↪ ℕ}

/-- Positivity, crossing and the linear correction equations on a short arc.
The active chart excludes the source and target marked modes separately. -/
structure StepControl (β E l u : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (x y : Table N w Pair) (s t : Node N w) (τ : ℝ) : Prop where
  duration : τ ∈ Icc l u
  positive : 0 < margin β E (Data.terminal (ContinuousLinearMap.fst ℝ ℝ ℝ) x)
    (Data.terminal (ContinuousLinearMap.snd ℝ ℝ ℝ) x) (markMode s) (x s)
  crossing : (localArc β E ω σ x s τ).1 (markMode t) = 0 ∧
    0 < (localArc β E ω σ x s τ).2 (markMode t)
  correction : ∃ A : Correction (Mode N),
    (∀ i : Mode N, i ∈ A.active ↔ i.val ∈ activeAt (edge s)) ∧
    A.LinearStep (markMode s) (markMode t) (x s) (localArc β E ω σ x s τ) ∧
    A.Fixed (markMode s) (markMode t) (y s) (y t)

variable {D : Data N w Pair} {time : Table N w Pair → Node N w → ℝ}
  {c : Table N w Pair → Table N w Pair} {x : Table N w Pair}

/-- Either copy of a middle has the same stored coordinates, but the
correction and the duration are taken from the outgoing edge only. -/
theorem Matches.exists_corrections {ω : Mode N → ℝ} {σ : ℕ → ℝ}
    (hm : Matches c (trialTransfer β E ω σ time) x) (hx : x ∈ D.box)
    (hc : ∀ s t, Step s t → StepControl β E l u ω σ x (c x) s t (time x s)) :
    ∃ C : Node N w → Correction (Mode N), ∀ k < (schedule ω x σ (time x) C).steps,
      (schedule ω x σ (time x) C).MatchedAt β E k := by
  have hs (s : Node N w) : ∃ A : Correction (Mode N), ∀ t, Step s t →
      Matched (β - Data.terminal (ContinuousLinearMap.fst ℝ ℝ ℝ) x)
        (rates ω σ s) (inputState β E x s) (time x s) (markMode s) (markMode t) (x s) (x t) A := by
    by_cases h : ∃ t, Step s t
    · obtain ⟨t, ht⟩ := h
      obtain ⟨A, ha, hlin, hfix⟩ := (hc s t ht).correction
      refine ⟨A, fun t' ht' => ?_⟩
      obtain rfl := (step_unique ht ht' rfl).2
      exact hm.local_match ht ha (hc _ _ ht).crossing hlin hfix
    · exact ⟨⟨∅, 0, 0, 0, 0⟩, fun t ht => (h ⟨t, ht⟩).elim⟩
  choose C hC using hs
  exact ⟨C, schedule_matched ω x σ (time x) C hx hC⟩

/-- Match the local sections in order, including the first section where
the omitted velocity must have a positive square root. -/
theorem Matches.exists_fits [Kirchhoff.Cascade.Growth] (hN : 0 < N) (hx : x ∈ D.box) (hr : D.R = Cascade.R α J)
    (hm : Matches c (trialTransfer β E (fun i => freq (e i.val)) (fun j => r * a^j) time) x)
    (hc : ∀ s t, Step s t → StepControl β E l u (fun i => freq (e i.val))
      (fun j => r * a^j) x (c x) s t (time x s)) :
    ∃ A : ArcTable N w, A.Fits e r a α J l u β E := by
  obtain ⟨C, hC⟩ := hm.exists_corrections hx hc
  refine ⟨⟨D, x, time x, C⟩, hx, hr, fun s t h => (hc s t h).duration, ?_, hC⟩
  have hk : 0 < offset w (4*N) := by
    simpa using offset_strictMono w (show 0 < 4*N by omega)
  obtain ⟨s, t, hs, he⟩ := step_at (w := w) (N := N) hk
  dsimp only [ArcTable.plan]
  rw [← he, schedule_mark, schedule_table _ _ _ _ _ hx, schedule_B, schedule_G]
  exact (hc s t hs).positive

/-- Use Brouwer on the actual update. In particular no convergence,
matching, or continuity of a choice of fixed points is required. -/
theorem ArcTable.exists_fits [Kirchhoff.Cascade.Growth] (hN : 0 < N)
    (hne : D.box.Nonempty) (hr : D.R = Cascade.R α J)
    (ht : ∀ s t, Step s t → ContinuousOn (fun x => time x s) D.box)
    (hu : ContinuousOn c D.box)
    (ha : ∀ x ∈ D.box, ActiveBounds D (c x))
    (hp : ∀ x ∈ D.box, PropagationBounds D (c x)
      (trialTransfer β E (fun i => freq (e i.val)) (fun j => r * a^j) time x))
    (hc : ∀ x ∈ D.box, ∀ s t, Step s t → StepControl β E l u (fun i => freq (e i.val))
      (fun j => r * a^j) x (c x) s t (time x s)) :
    ∃ A : ArcTable N w, A.Fits e r a α J l u β E := by
  obtain ⟨x, hx, hm⟩ := exists_matches hne hu
    (trialTransfer_continuousOn β E _ _ ht)
    (trialTransfer_symm_continuousOn β E _ _ ht) ha hp
  exact hm.exists_fits hN hx hr (hc x hx)

end Kirchhoff.Cascade.Trial
