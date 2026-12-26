module

public import Weights.OldPath

@[expose] public section

/-!
# Input estimates in physical time

Closeness up to the shorter arrival time and bounds for the slopes of
both coefficients imply closeness on the normalized unit interval. A
single smooth marked family can be read at two independent bounded
positive speeds in each generation.
-/

noncomputable section

namespace Kirchhoff.Weights.Old

open Cascade Gevrey.Averaging
open Set Real Period

variable {M L C a T T' δ : ℝ} {p q : Period}

/-- Only the coefficient on the intersection of the two time intervals
enters the difference estimate. Each slope bound is local to its own arc. -/
theorem Period.Close.of_physical {c d : ℝ → ℝ} (hT : 0 ≤ T) (hT' : 0 ≤ T')
    (hL : 0 ≤ L) (hc : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, |c u - c v| ≤ L * |u-v|)
    (hd : ∀ u ∈ Icc 0 T', ∀ v ∈ Icc 0 T', |d u - d v| ≤ L * |u-v|)
    (ht : |T - T'| ≤ δ)
    (he : ∀ u ∈ Icc 0 (min T T'), |c u - d u| ≤ δ) :
    Close (ofPhysical c T) (ofPhysical d T') ((1+L)*δ) := by
  have hδ := (abs_nonneg _).trans ht
  refine ⟨ht.trans (le_mul_of_one_le_left hδ (by linarith)), ?_⟩
  intro u hu
  have hx : T*u ∈ Icc 0 T := ⟨mul_nonneg hT hu.1, mul_le_of_le_one_right hT hu.2⟩
  have hy : T'*u ∈ Icc 0 T' := ⟨mul_nonneg hT' hu.1, mul_le_of_le_one_right hT' hu.2⟩
  have htime : |T*u - T'*u| ≤ δ := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans ht
  have h₁ := mul_le_mul_of_nonneg_left htime hL
  change |c (T*u) - d (T'*u)| ≤ _
  rcases le_total T T' with h|h
  · have hb := he (T*u) ⟨hx.1, le_min hx.2 (hx.2.trans h)⟩
    have hq := hd _ ⟨hx.1, hx.2.trans h⟩ _ hy
    exact (abs_sub_le _ (d (T*u)) _).trans ((add_le_add hb (hq.trans h₁)).trans_eq (by ring))
  · have hb := he (T'*u) ⟨hy.1, le_min (hy.2.trans h) hy.2⟩
    have hq := hc _ hx _ ⟨hy.1, hy.2.trans h⟩
    exact (abs_sub_le _ (c (T'*u)) _).trans ((add_le_add (hq.trans h₁) hb).trans_eq (by ring))

def Period.readAt (p : Period) (a : ℝ) : Period := ⟨p.duration/a, p.curve⟩

theorem Period.readAt_physical (c : ℝ → ℝ) (T : ℝ) (ha : 0 < a) :
    (ofPhysical c T).readAt a = ofPhysical (fun s => c (a*s)) (T/a) := by
  have h := retime_curve c T ha
  exact congrArg (Period.mk (T/a)) h.symm

theorem Period.readAt_mean (p : Period) (a : ℝ) :
    (p.readAt a).meanValue = p.meanValue := rfl

theorem Period.readAt_frame (p : Period) (ha : 0 < a) (ρ : ℝ) :
    (p.readAt a).B (a*ρ) = p.B ρ := by
  rw [B, B, speed, speed]
  dsimp only [readAt]
  rw [← mul_assoc, div_mul_cancel₀ _ ha.ne']

theorem Period.Close.readAt (h : Close p q δ) (hC : 1 ≤ C)
    (ha : Admissible C a) : Close (p.readAt a) (q.readAt a) (C * δ) := by
  have h₀ := ha.pos hC
  have hb : a⁻¹ ≤ C := by
    simpa using one_div_le_one_div_of_le (inv_pos.mpr (zero_lt_one.trans_le hC)) ha.1
  refine ⟨?_, fun u hu => (h.2 u hu).trans (le_mul_of_one_le_left h.nonneg hC)⟩
  dsimp only [Period.readAt]
  rw [← sub_div, abs_div, abs_of_pos h₀, div_eq_inv_mul]
  exact mul_le_mul hb h.1 (abs_nonneg _) (zero_le_one.trans hC)

variable (Q : Type*) [PseudoMetricSpace Q]

/-- A common ideal orbit, in units before the common frequency dilation. -/
structure Reference where
  orbit : Q → Period
  outgoing : ℕ → ℝ
  incoming : ℕ → ℝ

namespace Reference

variable {Q}

/-- Bounds in the unscaled model and the two uniformly bounded dilation
sequences. The scaled family may depend freely on its generation. -/
structure Regular (P : Reference Q) (C : ℝ) : Prop where
  valid : ∀ q, Valid C (P.orbit q)
  smooth : ∀ p q, Close (P.orbit p) (P.orbit q) (C * dist p q)
  out : ∀ j, Admissible C (P.outgoing j)
  inc : ∀ j, Admissible C (P.incoming j)

def outOrbit (P : Reference Q) (j : ℕ) (q : Q) := (P.orbit q).readAt (P.outgoing j)

def inOrbit (P : Reference Q) (j : ℕ) (q : Q) := (P.orbit q).readAt (P.incoming j)

def b (P : Reference Q) (q : Q) := (P.orbit q).meanValue

theorem regular_readAt (h : Valid C p) (hC : 1 ≤ C) (ha : Admissible C a) (hM : C^2 ≤ M) :
    Valid M (p.readAt a) := by
  have hp := zero_lt_one.trans_le hC
  have hc : C ≤ M := le_trans (by nlinarith) hM
  have hb : M⁻¹ ≤ C⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hp hc
  have h₀ := ha.pos hC
  have hl : M⁻¹ ≤ C⁻¹*C⁻¹ := by
    rw [← mul_inv, ← pow_two]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < C^2) hM
  have h₁ : a⁻¹ ≤ C := by
    simpa using one_div_le_one_div_of_le (inv_pos.mpr hp) ha.1
  have h₂ : C⁻¹ ≤ a⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le h₀ ha.2
  refine ⟨⟨?_, ?_⟩, h.2.1, fun u hu => ⟨hb.trans (h.2.2 u hu).1, (h.2.2 u hu).2.trans hc⟩⟩
  · change _ ≤ p.duration/a
    rw [div_eq_mul_inv]
    exact hl.trans (mul_le_mul h.1.1 h₂ (by positivity) (h.1.pos hC).le)
  · change p.duration/a ≤ _
    rw [div_eq_mul_inv]
    exact (mul_le_mul h.1.2 h₁ (by positivity) hp.le).trans ((pow_two _).symm.le.trans hM)

variable {P : Reference Q}

theorem Regular.motion (h : P.Regular C) (hC : 1 ≤ C) (ha : Admissible C a) (p q : Q) :
    Close ((P.orbit p).readAt a) ((P.orbit q).readAt a) (C^2 * dist p q) := by
  rw [pow_two, mul_assoc]
  exact (h.smooth p q).readAt hC ha

theorem Regular.mean_lipschitz (h : P.Regular C) (p q : Q) :
    |P.b p - P.b q| ≤ C * dist p q :=
  (h.smooth p q).mean_sub (h.valid _) (h.valid _)

end Reference

end Kirchhoff.Weights.Old
