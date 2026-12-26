module

public import Damping.SpectralOldClose

@[expose] public section

/-!
# Closing the old section estimate by induction

The two trials remain on the same physical scale until the old
last middle. At every such section the history error is bounded
first. This supplies the time and field estimates used by the
induction at all subsequent sections.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
open MeasureTheory Set Cascade Weights.Cluster
open Weights.Cluster.Extension (law lift base)
open Damping.Waits (cutoff)

variable {σ σ₀ : Type} {p p₀ M M₀ N n : ℕ} [NeZero p] [NeZero p₀]
  {c : Clock σ p M} {c₀ : Clock σ₀ p₀ M₀}
  {b R : ℝ} {D : Label → Param}
  {ν : ∀ i, Measure (Band (D i) (Damping.Waits.freq R b i.1))}
  [∀ i, IsProbabilityMeasure (ν i)]

variable {a : c.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1) (law ν (support M))}
  {a₀ : c₀.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1) (law ν (support M₀))}
  {V : ℕ → ℝ} {k i : ℕ} {α E J w : ℝ} {A : Finset (support M)}
  {H B C B₀ C₀ δ η e m : ℝ}
  {X X₀ : Type*} [TopologicalSpace X] [TopologicalSpace X₀]
  {z : X → c.Path} {z₀ : X₀ → c₀.Path}
  {κ : X → ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1)) (support M) → ℝ}
  {κ₀ : X₀ → ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1)) (support M₀) → ℝ}
  {L : ℕ → support M → ℝ} {L₀ : ℕ → support M₀ → ℝ}
  {τ τ₀ v : ℕ → ℝ} {x : X} {x₀ : X₀}

open Kirchhoff.Gevrey.Averaging (Admissible)

variable {start : ℕ} {ρ W d : ℕ → ℝ} {G P F : ℝ}
    {U : ℕ → Finset (support M)}

omit [TopologicalSpace X] [TopologicalSpace X₀] in
theorem OldClose.seed
    (h : OldClose a₀ a e w (z₀ x₀) (z x) (κ₀ x₀) (κ x) 0)
    (j : Label) (hj : j ∈ support M) :
    ‖a.seedAt (z x) (κ x) j - a₀.seedAt (z₀ x₀) (κ₀ x₀) j‖ ≤ w := by
  rw [norm_sub_rev,seedAt,seedAt,dite_eq_left hj]
  have hu := h.points ⟨_,hj⟩
  by_cases hj₀ : j ∈ support M₀
  · rw [dite_eq_left hj₀]
    rw [Extension.base_in _ _ hj₀] at hu
    exact hu
  rw [dite_eq_right hj₀]
  rw [Extension.base_out _ _ hj₀] at hu
  exact hu

omit [TopologicalSpace X] [TopologicalSpace X₀] in
theorem OldClose.time
    (h : OldClose a₀ a e w (z₀ x₀) (z x) (κ₀ x₀) (κ x) i) :
    |a₀.phaseTime (z₀ x₀) (κ₀ x₀) i - a.phaseTime (z x) (κ x) i| ≤ w :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans (h.arc 0 ⟨le_rfl,a.time⟩)

omit [TopologicalSpace X] [TopologicalSpace X₀] in
theorem OldClose.field
    (h : OldClose a₀ a e w (z₀ x₀) (z x) (κ₀ x₀) (κ x) i)
    (t : ℝ) (ht : t ∈ Icc 0 a.T) :
    |a₀.phaseField (z₀ x₀) (κ₀ x₀) i t - a.phaseField (z x) (κ x) i t| ≤ w :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans (h.arc t ht)

omit [TopologicalSpace X] in
theorem OldClose.tracks
    (h : OldClose a₀ a e w (z₀ x₀) (z x) (κ₀ x₀) (κ x) i)
    (q₀ : a₀.Trials z₀ κ₀ L₀ H B₀ C₀)
    (hi : i < c₀.N) (hF : Damping.Arcs.ceiling H ≤ F)
    (hD : Admissible F (a₀.phaseTime (z₀ x₀) (κ₀ x₀) i)) :
    a.TracksPeriod (z x) (κ x) i F w (a₀.phasePeriod (z₀ x₀) (κ₀ x₀) i) := by
  refine Trials.tracksPrevious _ _ q₀ x₀ hi hF hD h.time ?_
  intro t ht
  exact h.field t (Icc_subset_Icc_right
    ((min_le_right ..).trans (a.phaseTime_mem (z x) (κ x) i).2) ht)

set_option maxHeartbeats 450000 in
theorem old_history
    (q₀ : a₀.Trials z₀ κ₀ L₀ H B₀ C₀) (q : a.Trials z κ L H B C)
    (s₀ : a₀.Stops z₀ τ v (fun _ => m) κ₀) (s : a.Stops z τ v (fun _ => m) κ)
    (x₀ : X₀) (x : X)
    (hr : Ready b R α V c.short c.long k) (hm : Loss.Moments b R α 2 c.short)
    (hα : α ≤ R) (hδ : 0 < δ)
    (hc : Budget b P ρ W start c₀.N) (hP : 1 ≤ P) (hR : 14*P ≤ R)
    (hsmall : boxFactor b P (Fintype.card Letter) R ≤ 1)
    (hG : 1 ≤ G) (hGP : 4 * G^2 * (1+G) ≤ P)
    (hT : a.T ≤ G) (hK : Damping.Arcs.ceiling H ≤ G)
    (hC : C ≤ P) (hC₀ : C₀ ≤ P)
    (hRate : oldRate a.β H a.T δ η m E J ≤ G)
    (hρ : ∀ i < c₀.N, a.ρ i = ρ i)
    (hstep : ∀ i < c₀.N, OldStep a₀ a (U i) (L i) H α E J (W i) δ η (d i)
      (z₀ x₀) (z x) (κ₀ x₀) i) :
    (∀ i ≤ c₀.N, oldMass a₀ a (z₀ x₀) (z x) (κ₀ x₀) (κ x) i ≤
      boxFactor b P (Fintype.card Letter) R * W i) ∧
    (∀ i < c₀.N, OldClose a₀ a (d i) (oldRate a.β H a.T δ η m E J * W i)
      (z₀ x₀) (z x) (κ₀ x₀) (κ x) i) := by
  have hN : c₀.N ≤ c.N := by
    by_contra! hh
    exact (lt_irrefl _) (hstep _ hh).step
  have ht₀ := (hstep 0 a₀.start).duration.trans_le hT
  have h₀ := q₀.physical x₀ le_rfl ht₀ hK
  have h := q.physical x hN hT hK
  have hP' : G ≤ P := by nlinarith [sq_nonneg G, mul_nonneg (sq_nonneg G) (sub_nonneg.mpr hG)]
  have hclose (i : ℕ) (hi : i < c₀.N) := (hstep i hi).close q₀ q s₀ s hr hm hα
    (hc.pos _ hi.le).le hδ
  have hmass : ∀ i ≤ c₀.N, oldMass a₀ a (z₀ x₀) (z x) (κ₀ x₀) (κ x) i ≤
      boxFactor b P (Fintype.card Letter) R * W i := by
    refine oldMass_bound hc hP hR hsmall hG hGP h₀ h
      (fun i hi => (hstep i hi).scale.trans (hρ i hi)) hρ ?_ ?_ ?_
    · intro j hj
      exact ((q.scale x).centre ⟨_,hj⟩).trans
        (mul_le_mul_of_nonneg_right hC (Damping.Waits.freq_pos hr.rpos hr.apos _).le)
    · intro j hj
      have hw₀ := (hc.pos 0 (Nat.zero_le _)).le
      have hz := hclose 0 a₀.start (by rw [oldMass_zero]; exact hw₀)
      exact ⟨(q₀.seedAt_bound x₀ j).trans hC₀,
        (hz.seed j hj).trans (mul_le_mul_of_nonneg_right (hRate.trans hP') hw₀)⟩
    intro i hi hdev t ht
    have hu := Icc_subset_Icc_right
      ((min_le_right ..).trans (a.phaseTime_mem (z x) (κ x) i).2) ht
    exact ((hclose i hi hdev).arc t hu).trans (mul_le_mul_of_nonneg_right hRate
      (hc.pos _ hi.le).le)
  exact ⟨hmass,fun i hi => hclose _ hi
    ((hmass _ hi.le).trans (mul_le_of_le_one_left (hc.pos _ hi.le).le hsmall))⟩

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

