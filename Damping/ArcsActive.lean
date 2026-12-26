module

public import Damping.ArcsStability
public import Damping.ArcsEvent

@[expose] public section

/-!
# The short active system and its transverse stop

The scalar feedback estimate is used on at most three active pairs.
The remaining coordinates enter only through the stiffness offset.
This permits direct changes of frequencies, damping, initial pairs
and offset, including the frozen-parameter and reference comparisons.
-/

noncomputable section

namespace Damping.Arcs

open Set

variable {ι : Type*}

structure Active (A : Finset ι) (H T : ℝ) (ρ d : ι → ℝ) (c : ℝ → ℝ)
    (x v : ι → ℝ → ℝ) : Prop extends Signals A H T ρ d c x v where
  card : A.card ≤ 3
  freq : ∀ i ∈ A, |ρ i| ≤ H
  drag : ∀ i ∈ A, d i ≤ H
  initial : ∀ i ∈ A, amp (x i 0) (v i 0) ≤ H

/-- A common error bound on the input pairs, parameters and offset
of two active systems. -/
structure Aligned (A : Finset ι) (T ε : ℝ) (ρ d η e : ι → ℝ) (c b : ℝ → ℝ)
    (x v y w : ι → ℝ → ℝ) : Prop where
  nonneg : 0 ≤ ε
  freq : ∀ i ∈ A, |ρ i - η i| ≤ ε
  drag : ∀ i ∈ A, |d i - e i| ≤ ε
  initial : ∀ i ∈ A, deviation x v y w i ≤ ε
  offset : ∀ u ∈ Icc 0 T, |(c u - mass A x u) - (b u - mass A y u)| ≤ ε

variable {A : Finset ι} {H T ε s t m r σ τ D S : ℝ} {ρ d η e : ι → ℝ}
  {c b : ℝ → ℝ} {x v y w : ι → ℝ → ℝ} {i : ι}

theorem sum_three {f : ι → ℝ} {M : ℝ} (hc : A.card ≤ 3) (hM : 0 ≤ M)
    (hf : ∀ i ∈ A, f i ≤ M) : (∑ i ∈ A, f i) ≤ 3 * M := by
  have hh := Finset.sum_le_sum hf
  rw [Finset.sum_const, nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hM)

def activeInput (H T : ℝ) := 1 + (H+2) * (factor H T * (2 * H)) * T

def activeCoeff (H T : ℝ) :=
  feedback H T (3 * (H * (2 * H)^2)) * (1 + factor H T ^ 2 * (6 * H * activeInput H T))

def activePair (H T : ℝ) :=
  factor H T * (1 + (H * activeCoeff H T + H + 2) * (factor H T * H) * T)

def activeSpeed (H T : ℝ) :=
  (H * (1+H) + 2 * H) * (factor H T * H)

def speedError (H T : ℝ) := H * activePair H T + factor H T * H

def stoppedError (H T m : ℝ) := activePair H T + activeSpeed H T * (activePair H T / m)

theorem activeInput_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) : 0 ≤ activeInput H T := by
  have := factor_nonneg hH T
  unfold activeInput
  positivity

theorem activeCoeff_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) : 0 ≤ activeCoeff H T := by
  have hA := activeInput_nonneg hH hT
  have hB := zero_le_one.trans
    (feedback_ge_one hH (by positivity : 0 ≤ 3 * (H * (2 * H)^2)) T)
  unfold activeCoeff
  positivity

theorem activePair_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) : 0 ≤ activePair H T := by
  have hF := factor_nonneg hH T
  have hC := activeCoeff_nonneg hH hT
  unfold activePair
  positivity

theorem activeSpeed_nonneg (hH : 0 ≤ H) (T : ℝ) : 0 ≤ activeSpeed H T := by
  have := factor_nonneg hH T
  unfold activeSpeed
  positivity

theorem Active.amp_le (h : Active A H T ρ d c x v)
    (hi : i ∈ A) (ht : t ∈ Icc 0 T) :
    amp (x i t) (v i t) ≤ factor H T * H :=
  (h.toSignals.amp_le hi ht).trans
    (mul_le_mul_of_nonneg_left (h.initial i hi) (factor_nonneg h.control.pos.le T))

theorem Active.increment (h : Active A H T ρ d c x v) (hi : i ∈ A)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    amp (x i t - x i s) (v i t - v i s) ≤ activeSpeed H T * |t - s| := by
  have hH := h.control.pos.le
  have hF := factor_nonneg hH T
  have ha : |ρ i| * (1+H) + 2 * |d i| ≤ H * (1+H) + 2 * H := by
    rw [abs_of_nonneg (h.damp i hi)]
    exact add_le_add (mul_le_mul_of_nonneg_right (h.freq i hi) (by positivity))
      (mul_le_mul_of_nonneg_left (h.drag i hi) (by norm_num))
  exact (h.control.damped_increment (h.damp i hi) (h.solves i hi) ht hs).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul ha (mul_le_mul_of_nonneg_left (h.initial i hi) hF)
        (mul_nonneg hF (amp_nonneg _ _)) (by positivity)) (abs_nonneg _))


theorem Aligned.coeff (p : Aligned A T ε ρ d η e c b x v y w)
    (h : Active A H T ρ d c x v) (h' : Active A H T η e b y w)
    (ht : t ∈ Icc 0 T) : |c t - b t| ≤ activeCoeff H T * ε := by
  have hH := h.control.pos.le
  have hT := h.control.time
  have hε := p.nonneg
  have hF := factor_nonneg hH T
  have hA := activeInput_nonneg hH hT
  have hP (j) (hj : j ∈ A) : envelope x v y w j ≤ 2 * H := by
    rw [two_mul]
    exact add_le_add (h.initial j hj) (h'.initial j hj)
  have hU (j) (hj : j ∈ A) : deviation x v y w j +
      residual H T (ρ j) (η j) (d j) (e j) (2*H) ≤ activeInput H T * ε := by
    have hf := add_le_add (mul_le_mul_of_nonneg_right (p.freq j hj) hH)
      (mul_le_mul_of_nonneg_left (p.drag j hj) (by norm_num : (0:ℝ) ≤ 2))
    exact (add_le_add (p.initial j hj)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ factor H T * (2*H))) hT)).trans_eq
      (by unfold activeInput; ring)
  have hM : 0 ≤ 3 * (H * (2*H)^2) := by positivity
  have hsum : (∑ _ ∈ A, (2*H) * (activeInput H T * ε)) ≤ 6 * H * activeInput H T * ε :=
    (sum_three h.card (by positivity : 0 ≤ (2*H)*(activeInput H T * ε))
      (f := fun _ => (2*H)*(activeInput H T * ε)) (fun _ _ => le_rfl)).trans_eq (by ring)
  have hm : (∑ j ∈ A, |ρ j| * (2*H)^2) ≤ 3 * (H * (2*H)^2) :=
    sum_three h.card (by positivity) fun j hj =>
      mul_le_mul_of_nonneg_right (h.freq j hj) (sq_nonneg _)
  have hf (u) (hu : u ∈ Icc 0 T) : |c u - b u| ≤ ε + |mass A x u - mass A y u| := by
    rw [show c u - b u = (c u - mass A x u - (b u - mass A y u)) +
      (mass A x u - mass A y u) by ring]
    exact (abs_add_le _ _).trans (add_le_add (p.offset u hu) le_rfl)
  have hh := h.toSignals.stable h'.toSignals (P := fun _ => 2*H)
    (U := fun _ => activeInput H T * ε) hP hU
    (by positivity : 0 ≤ 6 * H * activeInput H T * ε) hM hε hsum hm hf ht
  exact hh.trans_eq (by unfold activeCoeff; ring)

theorem Aligned.pair (p : Aligned A T ε ρ d η e c b x v y w)
    (h : Active A H T ρ d c x v) (h' : Active A H T η e b y w)
    (hi : i ∈ A) (ht : t ∈ Icc 0 T) :
    amp (x i t - y i t) (v i t - w i t) ≤ activePair H T * ε := by
  have hH := h.control.pos.le
  have hT := h.control.time
  have hε := p.nonneg
  have hF := factor_nonneg hH T
  have hC := activeCoeff_nonneg hH hT
  have hδ := mul_nonneg hC hε
  have hh := h.control.compare h'.control (h.damp i hi) (h'.damp i hi)
    (h.solves i hi) (h'.solves i hi) hδ (fun _ hu => p.coeff h h' hu) ht
  have hf := add_le_add (add_le_add (mul_le_mul_of_nonneg_right (h.freq i hi) hδ)
    (mul_le_mul_of_nonneg_right (p.freq i hi) hH))
    (mul_le_mul_of_nonneg_left (p.drag i hi) (by norm_num : (0:ℝ) ≤ 2))
  have hp := mul_le_mul hf (mul_le_mul_of_nonneg_left (h'.initial i hi) hF)
    (mul_nonneg hF (amp_nonneg _ _)) (by positivity)
  exact hh.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (p.initial i hi) (mul_le_mul_of_nonneg_right hp hT)) hF).trans_eq
      (by unfold activePair; ring))


theorem Aligned.speed (p : Aligned A T ε ρ d η e c b x v y w)
    (h : Active A H T ρ d c x v) (h' : Active A H T η e b y w)
    (hi : i ∈ A) (ht : t ∈ Icc 0 T) :
    |ρ i * v i t - η i * w i t| ≤ speedError H T * ε := by
  have hH := h.control.pos.le
  have h₁ := (le_amp_snd _ _).trans (p.pair h h' hi ht)
  have h₂ := (le_amp_snd _ _).trans (h'.amp_le hi ht)
  rw [show ρ i * v i t - η i * w i t =
    ρ i * (v i t - w i t) + (ρ i - η i) * w i t by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul (h.freq i hi) h₁ (abs_nonneg _) hH)
    (mul_le_mul (p.freq i hi) h₂ (abs_nonneg _) p.nonneg)).trans_eq
    (by unfold speedError; ring)

/-- Existence and uniqueness in the chosen window by comparison with
one reference arc. The reference slope bound is only used at its mark. -/
theorem Aligned.hit (p : Aligned A T ε ρ d η e c b x v y w)
    (h : Active A H T ρ d c x v) (h' : Active A H T η e b y w)
    (hi : i ∈ A) (hg : Gate T τ r σ m)
    (hy : y i τ = 0) (hv : 3 * m ≤ σ * (η i * w i τ))
    (hr : H * activeSpeed H T * r ≤ m)
    (hsmall : activePair H T * ε < m * r)
    (hspeed : speedError H T * ε ≤ m) :
    ∃ D, Hit T τ r σ m (ρ i) (x i) (v i) D ∧ |D - τ| ≤ activePair H T * ε / m := by
  have hH := h.control.pos.le
  have hF := factor_nonneg hH T
  have hτ := Ioo_subset_Icc_self (hg.inside hg.center)
  refine hg.perturb (h.solves i hi) hy
    ((le_amp_fst _ _).trans (p.pair h h' hi hτ)) hsmall ?_
    (fun u hu => (p.speed h h' hi (Ioo_subset_Icc_self (hg.inside hu))).trans hspeed)
  refine fun _ hu => hg.reference h'.control (h'.solves i hi) (h'.damp i hi) hv ?_ hu
  have ha : |η i| * (1 + H) + 2 * |e i| ≤ H * (1+H) + 2 * H := by
    rw [abs_of_nonneg (h'.damp i hi)]
    exact add_le_add (mul_le_mul_of_nonneg_right (h'.freq i hi) (by positivity))
      (mul_le_mul_of_nonneg_left (h'.drag i hi) (by norm_num))
  have hb := mul_le_mul ha (mul_le_mul_of_nonneg_left (h'.initial i hi) hF)
    (mul_nonneg hF (amp_nonneg _ _)) (by positivity)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (h'.freq i hi) hb
    (mul_nonneg (by positivity) (mul_nonneg hF (amp_nonneg _ _))) hH) hg.width.le).trans hr

theorem Aligned.stop (p : Aligned A T ε ρ d η e c b x v y w)
    (h : Active A H T ρ d c x v) (h' : Active A H T η e b y w)
    (hi : i ∈ A) (u : Hit T τ r σ m (ρ i) (x i) (v i) D)
    (u' : Hit T τ r σ m (η i) (y i) (w i) S) :
    |D-S| ≤ activePair H T / m * ε ∧
    ∀ j ∈ A, amp (x j D - y j S) (v j D - w j S) ≤ stoppedError H T m * ε := by
  have hd := u.difference u' (h.solves i hi)
    ((le_amp_fst _ _).trans (p.pair h h' hi u'.mem))
  rw [← div_mul_eq_mul_div] at hd
  refine ⟨hd, fun j hj => ?_⟩
  refine (amp_dist _ _ (y j D) (w j D) _ _).trans ?_
  exact (add_le_add (p.pair h h' hj u.mem)
    ((h'.increment hj u.mem u'.mem).trans (mul_le_mul_of_nonneg_left hd
      (activeSpeed_nonneg h.control.pos.le T)))).trans_eq (by unfold stoppedError; ring)

end Damping.Arcs
