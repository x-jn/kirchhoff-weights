module

public import Damping.TransferShear
public import Damping.TransferJumps
public import Weights.OldPath

@[expose] public section

/-!
# Uniformly translating both the actual coefficient and the guide

The shift is the same at every node. It changes the common mean by a
constant and leaves all the errors unchanged. The two shears are paid
for only at the endpoints of the entire path.
-/

noncomputable section

namespace Damping.Transfer

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Products
open Kirchhoff.Cascade.PassiveTransfer (Op Pair)
open Kirchhoff.Weights.Old
open Kirchhoff.Weights.Old.Period
open Real

variable {k M r δ A : ℝ} {p q : Period} {D : Data} {L : Layout} {s t : ℕ}

theorem shear_control (hk : |k| ≤ 1) : Controlled 2 (shear k) := by
  have hnorm (k : ℝ) (hk : |k| ≤ 1) (z : Pair) : ‖shear k z‖ ≤ 2*‖z‖ := by
    rw [shear_apply, Prod.norm_mk, two_mul]
    refine max_le ((norm_fst_le z).trans (le_add_of_nonneg_right (norm_nonneg _)))
      ((norm_add_le _ _).trans (add_le_add (norm_snd_le _) ?_))
    rw [norm_mul, Real.norm_eq_abs k]
    exact (mul_le_of_le_one_left (norm_nonneg _) hk).trans (norm_fst_le _)
  have hlen (k : ℝ) (hk : |k| ≤ 1) (z : Pair) : length (shear k z) ≤ 2*length z := by
    have hz := length_nonneg z
    apply (sq_le_sq₀ (length_nonneg _) (by positivity)).mp
    rw [length_sq, mul_pow, length_sq]
    exact (shear_bounds (x := z.1) (v := z.2) hk).2.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Kirchhoff.Weights.Old.sq_nonneg z))
  have hn : |-k| ≤ 1 := by rwa [abs_neg]
  refine ⟨by norm_num, hnorm k hk, ?_, hlen k hk, ?_⟩
  · intro z
    simpa only [shear_cancel] using hnorm (-k) hn (shear k z)
  · intro z
    simpa only [shear_cancel] using hlen (-k) hn (shear k z)

theorem reduced_control (hk : |k| ≤ 1) {a : ℕ → Period} {ρ : ℕ → ℝ}
    (h : Controlled A (segment (fun j => (shift k (a j)).U (ρ j)) s t)) :
    Controlled (4*A) (segment (fun j => reduced k (a j) (ρ j)) s t) := by
  have hn : |-k| ≤ 1 := by rwa [abs_neg]
  rw [reduced_segment, show 4*A = 2*A*2 by ring]
  exact ((shear_control hn).mul h).mul (shear_control hk)

theorem shift_close (k : ℝ) (h : Close p q δ) : Close (shift k p) (shift k q) δ := by
  refine ⟨h.1, fun u hu => ?_⟩
  dsimp only [shift]
  rw [sub_sub_sub_cancel_right]
  exact h.2 u hu

theorem shift_mean (k : ℝ) (hc : Continuous p.curve) :
    (shift k p).meanValue = p.meanValue - k^2 := by
  have hi := hc.intervalIntegrable (0:ℝ) 1 (μ := MeasureTheory.volume)
  have hj := intervalIntegrable_const (μ := MeasureTheory.volume) (a := (0:ℝ))
    (b := (1:ℝ)) (c := k^2)
  dsimp only [meanValue, mean, shift]
  rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_const]
  simp

theorem shift_valid (hM : 1 ≤ M) (hk : k^2 ≤ (2*M)⁻¹)
    (h : Valid M p) : Valid (2*M) (shift k p) := by
  have hm := zero_lt_one.trans_le hM
  have h₁ : M ≤ 2*M := by linarith
  have h₂ : (2*M)⁻¹ ≤ M⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hm h₁
  have he : (2*M)⁻¹ + (2*M)⁻¹ = M⁻¹ := by field_simp; ring
  refine ⟨⟨h₂.trans h.1.1, h.1.2.trans h₁⟩, h.2.1.sub continuous_const, fun u hu => ?_⟩
  obtain ⟨hl, hu⟩ := h.2.2 u hu
  dsimp only [shift]
  exact ⟨by linarith only [hl, hk, he], by linarith only [hu, h₁, _root_.sq_nonneg k]⟩

def shiftedData (k : ℝ) (D : Data) : Data :=
  { arc := fun u => shift k (D.arc u)
    outOrbit := fun j u => shift k (D.outOrbit j u)
    inOrbit := fun j u => shift k (D.inOrbit j u)
    b := fun u => D.b u - k^2
    e := D.e }

theorem shiftedFits (h : D.Fits L M r s t) (hM : 1 ≤ M) (hk : k^2 ≤ (2*M)⁻¹)
    (hr : 0 ≤ r) : (shiftedData k D).Fits L (2*M) r s t := by
  have hm : M ≤ 2*M := by linarith
  refine ⟨fun u hs ht => shift_valid hM hk (h.actual u hs ht), h.nonneg,
    fun j u hs ht => shift_valid hM hk (h.outValid j u hs ht),
    fun j u hs ht => shift_valid hM hk (h.inValid j u hs ht), ?_, ?_,
    fun j u hs ht => shift_close k (h.outMove j u hs ht),
    fun j u hs ht => shift_close k (h.inMove j u hs ht), ?_, ?_⟩
  · intro j u hs ht
    dsimp only [shiftedData]
    rw [shift_mean k (h.outValid j u hs ht).2.1, h.outMean j u hs ht]
  · intro j u hs ht
    dsimp only [shiftedData]
    rw [shift_mean k (h.inValid j u hs ht).2.1, h.inMean j u hs ht]
  · intro j u hs ht hv hw
    exact (shift_close k (h.outNear j u hs ht hv hw)).mono
      (add_le_add (mul_le_mul_of_nonneg_right hm (pow_nonneg hr _)) le_rfl)
  · intro j u hs ht hv hw
    exact (shift_close k (h.inNear j u hs ht hv hw)).mono
      (add_le_add (mul_le_mul_of_nonneg_right hm (pow_nonneg hr _)) le_rfl)

end Damping.Transfer
