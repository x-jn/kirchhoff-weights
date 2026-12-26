module

public import Damping.ArcsFrozen
public import Damping.ArcsTransmission

@[expose] public section

/-!
# Two actual stops and their transfers

The coefficients are compared on the common window up to T. The
resulting bounds apply in particular up to the earlier stop. The
difference in durations is then included in both the original and
the reduced transfer estimates.
-/

noncomputable section

namespace Damping.Arcs

open Set

def sectionCoeff (H T m : ℝ) := coeffLip H T * initialLip H m
def sectionPair (H T m : ℝ) :=
  pairLip H T * (rootLip H m + 2 * H * initialLip H m)
def durationLip (H T m ν : ℝ) := sectionPair H T m / ν
def outputLip (H T m ν : ℝ) :=
  sectionPair H T m + activeSpeed (ceiling H) T * durationLip H T m ν
def lossLip (H T m ν : ℝ) :=
  rateLip H T * initialLip H m * T + 4 * ceiling H * durationLip H T m ν

variable {ι : Type*} [DecidableEq ι]
  {B A : Finset ι} {W L ρ d : ι → ℝ} {x v y w : ι → ℝ → ℝ}
  {β H T r m D τ a σ ν t s : ℝ} {i j : ι}

theorem OnSection.parameter (p : OnSection B A L x v y w i m D)
    (h : Bounded (B ∪ A) β H T r W ρ d x v)
    (h' : Bounded (B ∪ A) β H T r W ρ d y w)
    (hL : Scale (B ∪ A) H r W ρ d L) :
    ‖parameter (B ∪ A) B β x v 0 - parameter (B ∪ A) B β y w 0‖ ≤
      (2 + ceiling H) * sectionDelta (B ∪ A) B β L x v y w D := by
  obtain ⟨_,he,hB⟩ := p.parts (fun k hk => hL.nonneg k (Finset.subset_union_left hk)) β
  have hC := h.control.pos
  exact (h.parameter_initial h' Finset.subset_union_left
    (fun k hk => hL.one k (Finset.subset_union_left hk))).trans
      ((add_le_add he (mul_le_mul_of_nonneg_left hB (by positivity))).trans_eq (by ring))

theorem OnSection.pair (p : OnSection B A L x v y w i m D)
    (h : Bounded (B ∪ A) β H T r W ρ d x v)
    (h' : Bounded (B ∪ A) β H T r W ρ d y w)
    (hL : Scale (B ∪ A) H r W ρ d L) (hj : j ∈ A) (ht : t ∈ Icc 0 T) :
    amp (x j t - y j t) (v j t - w j t) ≤
      sectionPair H T m * sectionDelta (B ∪ A) B β L x v y w D := by
  have hH := h.toWindow.pos.le
  have hK := (gain_nonneg hH T).trans (gain_le_pairLip hH h.time)
  have hj' : j ∈ B ∪ A := Finset.subset_union_right hj
  have hh := h.pair_delta h' hL hj' ht
  rw [p.weight j hj, one_mul] at hh
  have hc := mul_le_mul (h.envelope_le h' hj') (p.full h h' hL)
    (distance_nonneg hL.nonneg x v y w) (by positivity)
  exact hh.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (p.active h h' hL j hj) hc) hK).trans_eq (by unfold sectionPair; ring))


theorem OnSection.duration (p : OnSection B A L x v y w i m D)
    (h : Bounded (B ∪ A) β H T r W ρ d x v)
    (h' : Bounded (B ∪ A) β H T r W ρ d y w)
    (hL : Scale (B ∪ A) H r W ρ d L) (hj : j ∈ A)
    (u : Hit T τ a σ ν (ρ j) (x j) (v j) t)
    (u' : Hit T τ a σ ν (ρ j) (y j) (w j) s) :
    |t - s| ≤ durationLip H T m ν * sectionDelta (B ∪ A) B β L x v y w D := by
  have hd := u.difference u' (h.signals.solves j (Finset.subset_union_right hj))
    ((le_amp_fst _ _).trans (p.pair h h' hL hj u'.mem))
  exact hd.trans_eq (div_mul_eq_mul_div _ _ _).symm

theorem OnSection.output (p : OnSection B A L x v y w i m D)
    (h : Bounded (B ∪ A) β H T r W ρ d x v)
    (h' : Bounded (B ∪ A) β H T r W ρ d y w)
    (hL : Scale (B ∪ A) H r W ρ d L) (hj : j ∈ A)
    (u : Hit T τ a σ ν (ρ j) (x j) (v j) t)
    (u' : Hit T τ a σ ν (ρ j) (y j) (w j) s) :
    ∀ k ∈ A, amp (x k t - y k s) (v k t - w k s) ≤
      outputLip H T m ν * sectionDelta (B ∪ A) B β L x v y w D := by
  have hρ (k) (hk : k ∈ A) : |ρ k| ≤ H := by
    simpa only [p.weight k hk, mul_one] using hL.freq k (Finset.subset_union_right hk)
  have ha := h'.active Finset.subset_union_right p.card hρ
  have hd := p.duration h h' hL hj u u'
  intro k hk
  exact (amp_dist _ _ (y k t) (w k t) _ _).trans ((add_le_add
    (p.pair h h' hL hk u.mem) ((ha.increment hk u.mem u'.mem).trans
      (mul_le_mul_of_nonneg_left hd (activeSpeed_nonneg h.control.pos.le T)))).trans_eq
      (by unfold outputLip; ring))


theorem OnSection.loss (p : OnSection B A L x v y w i m D)
    (h : Bounded (B ∪ A) β H T r W ρ d x v)
    (h' : Bounded (B ∪ A) β H T r W ρ d y w)
    (hL : Scale (B ∪ A) H r W ρ d L) (hj : j ∈ A)
    (u : Hit T τ a σ ν (ρ j) (x j) (v j) t)
    (u' : Hit T τ a σ ν (ρ j) (y j) (w j) s) :
    |Arcs.loss (B ∪ A) d v 0 t - Arcs.loss (B ∪ A) d w 0 s| ≤
      lossLip H T m ν * r * sectionDelta (B ∪ A) B β L x v y w D := by
  have hC := h.control.pos
  have hR : 0 ≤ rateLip H T := by unfold rateLip; positivity
  have hD := p.full h h' hL
  have hd := p.duration h h' hL hj u u'
  have h₀ := (distance_nonneg hL.nonneg x v y w).trans hD
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hD hR)
    u.mem.2 u.mem.1 (mul_nonneg hR h₀)
  exact (h.loss_delta h' hL u.mem u'.mem).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hh
      (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 4 * ceiling H))) h.scale).trans_eq
      (by unfold lossLip; ring))

/-- The continuous coefficient used in the physical and reduced
operators. Any zero coordinate can use the same coefficient. -/
def curve (I : Finset ι) (β T : ℝ) (x : ι → ℝ → ℝ) :=
  extend T (stiffness I β x)

variable {I : Finset ι}

omit [DecidableEq ι] in
theorem Bounded.continuous (h : Bounded I β H T r W ρ d x v) :
    Continuous (curve I β T x) := h.control.continuous_extend

omit [DecidableEq ι] in
theorem Bounded.curve_control (h : Bounded I β H T r W ρ d x v) :
    Control (ceiling H) T (curve I β T x) :=
  h.control.congr fun _ hu => extend_eq _ hu

omit [DecidableEq ι] in
theorem Bounded.tilt (h : Bounded I β H T r W ρ d x v) {k : ℝ}
    (hk : |k| ≤ 1) (hk₂ : 2 * k^2 ≤ β) : Tilt (2 * ceiling H) T k (curve I β T x) := by
  refine h.curve_control.tilt hk ?_
  intro u hu
  rw [curve, extend_eq _ hu]
  exact hk₂.trans (stiffness_ge _ _ _ _)

omit [DecidableEq ι] in
theorem Bounded.transmit (h : Bounded I β H T r W ρ d x v) (hi : i ∈ I)
    {k : ℝ} (hd : d i = ρ i * k) (ht : t ∈ Icc 0 T) :
    (x i t, v i t) =
      Real.exp (-d i * t) • Rop k (curve I β T x) (ρ i) t (x i 0, v i 0) :=
  (h.signals.solves i hi).transmit h.control hd ht

omit [DecidableEq ι] in
theorem Bounded.original (h : Bounded I β H T r W ρ d x v) (hi : i ∈ I)
    {k : ℝ} (hd : d i = ρ i * k) (ht : t ∈ Icc 0 T) :
    (x i t, v i t) = Oop k (curve I β T x) (ρ i) t (x i 0, v i 0) := by
  rw [h.transmit hi hd ht, hd]
  rfl


def reducedLip (H T m ν : ℝ) :=
  8 * factor (2*ceiling H) T ^ 2 * T * sectionCoeff H T m +
  4 * (1+2*ceiling H) * factor (2*ceiling H) T * durationLip H T m ν

def originalLip (H T m ν : ℝ) :=
  factor (ceiling H) T ^ 2 * T * sectionCoeff H T m +
  ((1+ceiling H)+2) * factor (ceiling H) T * durationLip H T m ν

theorem OnSection.curves (p : OnSection B A L x v y w i m D)
    (h : Bounded (B ∪ A) β H T r W ρ d x v)
    (h' : Bounded (B ∪ A) β H T r W ρ d y w)
    (hL : Scale (B ∪ A) H r W ρ d L) (u : ℝ) (hu : u ∈ Icc 0 T) :
    |curve (B ∪ A) β T x u - curve (B ∪ A) β T y u| ≤
      sectionCoeff H T m * sectionDelta (B ∪ A) B β L x v y w D := by
  rw [curve, curve, extend_eq _ hu, extend_eq _ hu]
  exact p.coeff h h' hL hu

/-- Fixed frequency and damping, two different actual states. -/
theorem OnSection.transfer (p : OnSection B A L x v y w i m D)
    (h : Bounded (B ∪ A) β H T r W ρ d x v)
    (h' : Bounded (B ∪ A) β H T r W ρ d y w)
    (hL : Scale (B ∪ A) H r W ρ d L) (hj : j ∈ A)
    (u : Hit T τ a σ ν (ρ j) (x j) (v j) t)
    (u' : Hit T τ a σ ν (ρ j) (y j) (w j) s)
    {k : ℝ} (hk : |k| ≤ 1) (hk₂ : 2*k^2 ≤ β) (ρ₀ : ℝ) :
    ‖Rop k (curve (B ∪ A) β T x) ρ₀ t - Rop k (curve (B ∪ A) β T y) ρ₀ s‖ ≤
      reducedLip H T m ν * |ρ₀| * sectionDelta (B ∪ A) B β L x v y w D := by
  have hcd := p.curves h h' hL
  have hδ := (abs_nonneg _).trans (hcd t u.mem)
  have hd := p.duration h h' hL hj u u'
  have hh := (h.tilt hk hk₂).transfer_compare (h'.tilt hk hk₂) h.continuous h'.continuous
    (rfl : ρ₀*k = ρ₀*k) (rfl : ρ₀*k = ρ₀*k) hδ hcd u.mem u'.mem
  have hH := h.control.pos
  have hF := factor_nonneg (by positivity : 0 ≤ 2 * ceiling H) T
  simp only [scaleDiff, discrepancy, sub_self, abs_zero, zero_mul, mul_zero, add_zero] at hh
  exact hh.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by positivity :
    0 ≤ 4 * (1 + 2 * ceiling H) * factor (2 * ceiling H) T * |ρ₀|))).trans_eq
      (by unfold reducedLip; ring))


theorem OnSection.original (p : OnSection B A L x v y w i m D)
    (h : Bounded (B ∪ A) β H T r W ρ d x v)
    (h' : Bounded (B ∪ A) β H T r W ρ d y w)
    (hL : Scale (B ∪ A) H r W ρ d L) (hj : j ∈ A)
    (u : Hit T τ a σ ν (ρ j) (x j) (v j) t)
    (u' : Hit T τ a σ ν (ρ j) (y j) (w j) s)
    {k ρ₀ : ℝ} (hk : |k| ≤ 1) (hd₀ : 0 ≤ ρ₀*k) :
    ‖Oop k (curve (B ∪ A) β T x) ρ₀ t - Oop k (curve (B ∪ A) β T y) ρ₀ s‖ ≤
      originalLip H T m ν * |ρ₀| * sectionDelta (B ∪ A) B β L x v y w D := by
  have hcd := p.curves h h' hL
  have hδ := (abs_nonneg _).trans (hcd t u.mem)
  have hd := p.duration h h' hL hj u u'
  have hh := h.curve_control.original_compare h'.curve_control h.continuous h'.continuous
    (rfl : ρ₀*k = ρ₀*k) (rfl : ρ₀*k = ρ₀*k) hd₀ hd₀ hδ hcd u.mem u'.mem
  have hH := h.control.pos
  have hF := factor_nonneg hH.le T
  have hκ : |ρ₀*k| ≤ |ρ₀| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hk
  have hu : |ρ₀| * (1+ceiling H) + 2 * |ρ₀*k| ≤ |ρ₀| * (1+ceiling H) + 2 * |ρ₀| :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hκ (by norm_num))
  have hs := mul_le_mul (mul_le_mul_of_nonneg_right hu hF) hd (abs_nonneg _) (by positivity)
  simp only [origDiff, sub_self, abs_zero, zero_mul, mul_zero, add_zero] at hh
  exact hh.trans ((add_le_add le_rfl hs).trans_eq (by unfold originalLip; ring))

end Damping.Arcs
