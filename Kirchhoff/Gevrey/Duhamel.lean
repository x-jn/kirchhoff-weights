module

public import Kirchhoff.Cascade.FarTransfer
public import Kirchhoff.Cascade.ModalTransfer

@[expose] public section

/-!
# Frequency-uniform comparison for passive oscillators

The energy of a forced difference includes the squared forcing bound. This
yields a two-sided bound also at zero, without differentiating a square root.
The frequency cancels from the homogeneous energy derivative.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Duhamel

open Set Cascade
open Cascade.PassiveTransfer (transfer transfer_self solves)
open Cascade.Gluing (Pair)

structure Control (M T : ℝ) (c : ℝ → ℝ) : Prop where
  one : 1 ≤ M
  time : 0 ≤ T
  continuous : Continuous c
  bounds : ∀ s ∈ Icc 0 T, ∃ d, HasDerivAt c d s ∧ Far.Bounds M (c s) d 0

variable {M T ρ F s t δ : ℝ} {c b x v f : ℝ → ℝ}

/-- Bound on the propagator across any two times in a single controlled arc. -/
def growth (M T : ℝ) : ℝ :=
  Real.sqrt (M * Real.exp ((M^2 + 1) * T) * (M + 1))

def augmented (F c x v : ℝ) : ℝ := c * x ^ 2 + v ^ 2 + F ^ 2

theorem growth_nonneg (M T : ℝ) : 0 ≤ growth M T := Real.sqrt_nonneg _

theorem Control.pos (h : Control M T c) : 0 < M := zero_lt_one.trans_le h.one

theorem Control.coeff (h : Control M T c) (ht : t ∈ Icc 0 T) :
    0 < c t ∧ c t ≤ M ∧ (c t)⁻¹ ≤ M := by
  obtain ⟨_, _, hd⟩ := h.bounds t ht
  exact ⟨hd.pos, hd.upper, hd.inverse⟩

theorem coords (z : Pair) : |z.1| ≤ ‖z‖ ∧ |z.2| ≤ ‖z‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨le_max_left .., le_max_right ..⟩

private theorem augmented_rate {d k X V g : ℝ}
    (hc : Far.Bounds M k d 0) (hf : |g| ≤ F) :
    |d * X ^ 2 + 2 * V * g| ≤ (M ^ 2 + 1) * augmented F k X V := by
  have hm := hc.Mpos
  have hk := hc.pos
  have hM : 1 ≤ M * k := by
    simpa [hk.ne'] using mul_le_mul_of_nonneg_right hc.inverse hk.le
  have hd : |d * X ^ 2| ≤ M ^ 2 * (k * X ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg X)]
    calc
      _ ≤ M * X^2 := mul_le_mul_of_nonneg_right hc.first (sq_nonneg _)
      _ ≤ M * X^2 * (M*k) := le_mul_of_one_le_right (by positivity) hM
      _ = _ := by ring
  have hg : |2 * V * g| ≤ V^2 + F^2 := by
    rw [abs_le]
    have hs := pow_le_pow_left₀ (abs_nonneg _) hf 2
    rw [sq_abs] at hs
    constructor <;> nlinarith only [hs, sq_nonneg (V-g), sq_nonneg (V+g)]
  apply (abs_add_le ..).trans
  apply (add_le_add hd hg).trans
  unfold augmented
  nlinarith only [show 0 ≤ M^2 * (V^2 + F^2) by positivity,
    show 0 ≤ k * X^2 by positivity]

private theorem augmented_bounds {d k X V : ℝ}
    (hc : Far.Bounds M k d 0) (hF : 0 ≤ F) :
    ‖(X,V)‖ ^ 2 ≤ M * augmented F k X V ∧
    augmented F k X V ≤ (M+1) * (‖(X,V)‖ + F) ^ 2 := by
  have hm := hc.Mpos
  have hk := hc.pos
  have hM : 1 ≤ M * k := by
    simpa [hk.ne'] using mul_le_mul_of_nonneg_right hc.inverse hk.le
  have h1 := mul_le_mul_of_nonneg_right hM (sq_nonneg X)
  have h2 := mul_le_mul_of_nonneg_right hc.one (sq_nonneg V)
  have h3 : 0 ≤ M * F^2 := by positivity
  unfold augmented
  constructor
  · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_def]
    split <;> rw [sq_abs] <;>
      nlinarith only [h1, h2, h3, sq_nonneg X, sq_nonneg V]
  · have hs := coords (X,V)
    have hx := pow_le_pow_left₀ (abs_nonneg _) hs.1 2
    have hv := pow_le_pow_left₀ (abs_nonneg _) hs.2 2
    dsimp only at hx hv
    rw [sq_abs] at hx hv
    apply le_trans (b := M * ‖(X,V)‖^2 + ‖(X,V)‖^2 + F^2)
    · exact add_le_add_left (add_le_add (mul_le_mul hc.upper hx (sq_nonneg X) hm.le) hv) _
    · nlinarith only [show 0 ≤ (M+1) * ‖(X,V)‖ * F by positivity, h3]

theorem Control.forced_bound (hc : Control M T c)
    (hx : ∀ u, HasDerivAt x (ρ * v u) u)
    (hv : ∀ u, HasDerivAt v (-ρ * c u * x u + f u) u)
    (hf : ∀ u ∈ Icc 0 T, |f u| ≤ F)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖(x t, v t)‖ ≤ growth M T * (‖(x s, v s)‖ + F) := by
  let E := fun u => augmented F (c u) (x u) (v u)
  let G := fun u => deriv c u * x u ^ 2 + 2 * v u * f u
  have hF := (abs_nonneg _).trans (hf s hs)
  have hM := hc.pos
  have hE (u : ℝ) (hu : u ∈ Icc 0 T) : 0 ≤ E u := by
    have hp := (hc.coeff hu).1
    unfold E augmented
    positivity
  have hd (u : ℝ) (hu : u ∈ Icc 0 T) : HasDerivAt E (G u) u := by
    obtain ⟨d, h, _⟩ := hc.bounds u hu
    refine (((h.fun_mul ((hx u).fun_pow 2)).add ((hv u).fun_pow 2)).add_const
      (F ^ 2)).congr_deriv ?_
    simp only [G, h.deriv, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hg (u : ℝ) (hu : u ∈ Icc 0 T) : |G u| ≤ (M ^ 2 + 1) * E u := by
    obtain ⟨d,h,hk⟩ := hc.bounds u hu
    unfold G
    rw [h.deriv]
    exact augmented_rate hk (hf u hu)
  have hdist (a b : ℝ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
      Far.Distortion ((M ^ 2 + 1) * T) (E a) (E b) := by
    have sub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.1 hb.2
    exact (Far.Distortion.of_deriv hab (fun u hu => hd u (sub hu))
      (fun u hu => hg u (sub hu))).mono (hE _ ha) (hE _ hb)
        (mul_le_mul_of_nonneg_left ((sub_le_self b ha.1).trans hb.2) (by positivity))
  have hst : E t ≤ Real.exp ((M ^ 2 + 1) * T) * E s := by
    rcases le_total s t with h | h
    · exact (hdist s t hs ht h).forward
    · exact (hdist t s ht hs h).backward
  obtain ⟨_, _, hb⟩ := hc.bounds s hs
  obtain ⟨_, _, he⟩ := hc.bounds t ht
  unfold growth
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ M * E t := (augmented_bounds he hF).1
    _ ≤ M * (Real.exp ((M ^ 2 + 1) * T) * E s) :=
      mul_le_mul_of_nonneg_left hst hM.le
    _ ≤ M * (Real.exp ((M ^ 2 + 1) * T) *
          ((M + 1) * (‖(x s, v s)‖ + F) ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (augmented_bounds hb hF).2 (Real.exp_pos _).le) hM.le
    _ = _ := by ring

/-- All subintervals, including backward propagation, use the same constant. -/
theorem Control.apply_bound (hc : Control M T c) (ρ : ℝ)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : Pair) :
    ‖transfer c ρ s t z‖ ≤ growth M T * ‖z‖ := by
  let Z := fun u => transfer c ρ s u z
  have h := hc.forced_bound (x := fun u => (Z u).1) (v := fun u => (Z u).2)
    (ρ := ρ) (f := fun _ => 0) (F := 0)
    (fun u => (solves hc.continuous ρ s z u).1)
    (fun u => by simpa only [add_zero] using (solves hc.continuous ρ s z u).2)
    (fun u _ => by simp) hs ht
  simpa [Z, transfer_self hc.continuous] using h

theorem Control.transfer_bound (hc : Control M T c) (ρ : ℝ)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖transfer c ρ s t‖ ≤ growth M T :=
  ContinuousLinearMap.opNorm_le_bound _ (growth_nonneg ..) (hc.apply_bound ρ hs ht)


/-- Stability for two propagators at the same times. No factor growing
exponentially with the tested frequency enters the estimate. -/
theorem Control.coeff_diff (hc : Control M T c) (hb : Control M T b)
    (hδ : ∀ u ∈ Icc 0 T, |c u - b u| ≤ δ) (hr : 0 ≤ ρ)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖transfer c ρ s t - transfer b ρ s t‖ ≤ growth M T ^ 2 * ρ * δ := by
  have hp := (abs_nonneg _).trans (hδ s hs)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  let U := fun u => transfer c ρ s u z
  let V := fun u => transfer b ρ s u z
  let Y := fun u => U u - V u
  let g := fun u => -ρ * (c u - b u) * (V u).1
  have hg (u : ℝ) (hu : u ∈ Icc 0 T) :
      |g u| ≤ ρ * δ * (growth M T * ‖z‖) := by
    unfold g
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hr]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hδ u hu) hr)
      ((coords (V u)).1.trans (hb.apply_bound ρ hs hu z)) (abs_nonneg _) (by positivity)
  have h := hc.forced_bound (x := fun u => (Y u).1) (v := fun u => (Y u).2)
    (ρ := ρ) (f := g) (F := ρ * δ * (growth M T * ‖z‖))
    (fun u => by
      apply (((solves hc.continuous ρ s z u).1).sub
        (solves hb.continuous ρ s z u).1).congr_deriv
      simp only [Y, U, V, Prod.snd_sub, mul_sub])
    (fun u => by
      apply (((solves hc.continuous ρ s z u).2).sub
        (solves hb.continuous ρ s z u).2).congr_deriv
      simp only [Y, U, V, g, Prod.fst_sub]
      ring)
    hg hs ht
  have hys : Y s = 0 := by simp [Y, U, V, transfer_self hc.continuous, transfer_self hb.continuous]
  simp only [Prod.mk.eta, hys, norm_zero, zero_add] at h
  exact h.trans_eq (by ring)


private theorem increment {φ g : ℝ → ℝ} {L : ℝ} (hd : ∀ u, HasDerivAt φ (g u) u)
    (h : ∀ u ∈ Icc 0 T, |g u| ≤ L)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |φ s - φ t| ≤ L * |s - t| := by
  have aux (a b : ℝ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
      |φ b - φ a| ≤ L * |b - a| := by
    have hi := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u _ => (hd u).hasDerivWithinAt) (fun u (hu : u ∈ Ico a b) => by
        rw [Real.norm_eq_abs]
        exact h u (Icc_subset_Icc ha.1 hb.2 (Ico_subset_Icc_self hu))) b
      (right_mem_Icc.mpr hab)
    rwa [Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hab)] at hi
  rcases le_total s t with hst | hst
  · rw [abs_sub_comm, abs_sub_comm s]
    exact aux s t hs ht hst
  · exact aux t s ht hs hst

/-- Changing the terminal time of a transfer costs one power of frequency. -/
theorem Control.stop_diff (hc : Control M T c) (hr : 0 ≤ ρ)
    {u : ℝ} (hu : u ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖transfer c ρ u s - transfer c ρ u t‖ ≤ M * growth M T * ρ * |s - t| := by
  have hM := hc.pos
  have hG := growth_nonneg M T
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  let Z := fun r => transfer c ρ u r z
  have hs' := solves hc.continuous ρ u z
  have hA (r : ℝ) (h : r ∈ Icc 0 T) : |ρ * (Z r).2| ≤ M * growth M T * ρ * ‖z‖ := by
    rw [abs_mul, abs_of_nonneg hr]
    calc
      _ ≤ ρ * (growth M T * ‖z‖) := mul_le_mul_of_nonneg_left
        ((coords (Z r)).2.trans (hc.apply_bound ρ hu h z)) hr
      _ ≤ M * (ρ * (growth M T * ‖z‖)) := le_mul_of_one_le_left (by positivity) hc.one
      _ = _ := by ring
  have hB (r : ℝ) (h : r ∈ Icc 0 T) :
      |-ρ * c r * (Z r).1| ≤ M * growth M T * ρ * ‖z‖ := by
    obtain ⟨h₁,h₂,_⟩ := hc.coeff h
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hr, abs_of_pos h₁]
    calc
      _ ≤ ρ * M * (growth M T * ‖z‖) := mul_le_mul (mul_le_mul_of_nonneg_left h₂ hr)
        ((coords (Z r)).1.trans (hc.apply_bound ρ hu h z)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  change ‖Z s - Z t‖ ≤ _
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_right_comm _ |s - t|]
  exact max_le (increment (fun r => (hs' r).1) hA hs ht)
    (increment (fun r => (hs' r).2) hB hs ht)

/-- The same estimate when the lower endpoint moves. -/
theorem Control.start_diff (hc : Control M T c) (hr : 0 ≤ ρ)
    {u : ℝ} (hu : u ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖transfer c ρ s u - transfer c ρ t u‖ ≤ M * growth M T ^ 2 * ρ * |s - t| := by
  have hG := growth_nonneg M T
  have eq : transfer c ρ s u - transfer c ρ t u =
      transfer c ρ t u * (transfer c ρ s t - transfer c ρ s s) := by
    rw [mul_sub, PassiveTransfer.cocycle hc.continuous, transfer_self hc.continuous, mul_one]
  rw [eq]
  apply (norm_mul_le ..).trans
  refine (mul_le_mul (hc.transfer_bound ρ ht hu) (hc.stop_diff hr hs ht hs)
    (norm_nonneg _) hG).trans_eq ?_
  rw [abs_sub_comm t]
  ring

/-- A constant common to both orientations. -/
def lip (M T : ℝ) : ℝ :=
  M * growth M T + M * growth M T ^ 2 + growth M T ^ 2

theorem lip_nonneg (hM : 0 ≤ M) (T : ℝ) : 0 ≤ lip M T := by
  have := growth_nonneg M T
  unfold lip
  positivity

theorem Control.transfer_diff (hc : Control M T c) (hb : Control M T b)
    (hδ : ∀ u ∈ Icc 0 T, |c u - b u| ≤ δ) (hr : 0 ≤ ρ)
    {u : ℝ} (hu : u ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖transfer c ρ u s - transfer b ρ u t‖ ≤ lip M T * ρ * (δ + |s - t|) := by
  have hM := hc.pos
  have hG := growth_nonneg M T
  have hp := (abs_nonneg _).trans (hδ s hs)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (transfer c ρ u t) _).trans
  apply (add_le_add (hc.stop_diff hr hu hs ht) (hc.coeff_diff hb hδ hr hu ht)).trans
  rw [mul_add]
  refine le_trans ?_ (le_of_eq (add_comm _ _))
  unfold lip
  gcongr <;> linarith [sq_nonneg (growth M T), show 0 ≤ M * growth M T^2 by positivity,
    show 0 ≤ M * growth M T by positivity]

theorem Control.reverse_diff (hc : Control M T c) (hb : Control M T b)
    (hδ : ∀ u ∈ Icc 0 T, |c u - b u| ≤ δ) (hr : 0 ≤ ρ)
    {u : ℝ} (hu : u ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖transfer c ρ s u - transfer b ρ t u‖ ≤ lip M T * ρ * (δ + |s - t|) := by
  have hM := hc.pos
  have hG := growth_nonneg M T
  have hp := (abs_nonneg _).trans (hδ s hs)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (transfer c ρ t u) _).trans
  apply (add_le_add (hc.start_diff hr hu hs ht) (hc.coeff_diff hb hδ hr ht hu)).trans
  rw [mul_add]
  refine le_trans ?_ (le_of_eq (add_comm _ _))
  unfold lip
  gcongr <;> linarith [sq_nonneg (growth M T), show 0 ≤ M * growth M T^2 by positivity,
    show 0 ≤ M * growth M T by positivity]

end Kirchhoff.Gevrey.Duhamel
