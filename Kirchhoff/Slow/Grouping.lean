module

public import Kirchhoff.Slow.Forced
public import Kirchhoff.Slow.TranslatedLimits

@[expose] public section

/-!
# Passage from elementary hits to full physical returns

The sampling partition may use different period lengths on its tails and
one finite middle flight. An impulse at a sampled index is inserted at the
corresponding elementary hit. No summation over a long group is needed in
the inverse norm bound. A within-group bound is used only for uniqueness.
-/

noncomputable section

namespace Kirchhoff.Slow.Matching.Partition

open Bilateral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : ℤ → E →L[ℝ] E} {K R : ℝ} {N : ℕ}

variable (s : Partition)

/-- Product along the first n elementary flights of group k, in time order. -/
def productTo (A : ℤ → E →L[ℝ] E) (k : ℤ) : ℕ → E →L[ℝ] E
  | 0 => ContinuousLinearMap.id ℝ E
  | n+1 => A (s.start k + n) ∘L productTo A k n

def grouped (A : ℤ → E →L[ℝ] E) (k : ℤ) : E →L[ℝ] E :=
  s.productTo A k (s.length k)

/-- Place an impulse only at the sampled hit. -/
def insert {Y : Type*} [Zero Y] (b : ℤ → Y) (i : ℤ) : Y :=
  if s.offset i = 0 then b (s.block i) else 0

theorem insert_start {Y : Type*} [Zero Y] (b : ℤ → Y) (k : ℤ) :
    s.insert b (s.start k) = b k := by
  obtain ⟨hb, ho⟩ := s.position k (s.length_pos k)
  simp only [Nat.cast_zero, add_zero] at hb ho
  rw [insert, ho, ite_eq_left rfl, hb]

theorem insert_inside {Y : Type*} [Zero Y] (b : ℤ → Y) (k : ℤ) {n : ℕ}
    (hn : 0 < n) (hl : n < s.length k) :
    s.insert b (s.start k + n) = 0 := by
  rw [insert, (s.position k hl).2, ite_eq_right hn.ne']

omit [NormedSpace ℝ E] in
theorem insert_bound {b : ℤ → E} {M : ℝ} (hb : ∀ i, ‖b i‖ ≤ M) (i : ℤ) :
    ‖s.insert b i‖ ≤ M := by
  rw [insert]
  split
  · exact hb _
  · rw [norm_zero]
    exact (norm_nonneg _).trans (hb 0)

/-- Sampling a forced solution exactly respects both edges of every block. -/
theorem sample {x b : ℤ → E}
    (hx : ∀ i, x (i + 1) = A i (x i) + s.insert b (i + 1)) (k : ℤ) :
    x (s.start (k + 1)) = s.grouped A k (x (s.start k)) + b (k + 1) := by
  have hj (n : ℕ) (hn : n < s.length k) :
      x (s.start k + n) = s.productTo A k n (x (s.start k)) := by
    induction n with
    | zero => simp [productTo]
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, hx, ih (by omega), productTo]
      have h₀ := s.insert_inside b k (Nat.succ_pos n) hn
      rw [Nat.cast_succ, ← add_assoc] at h₀
      rw [h₀, add_zero]
      rfl
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (s.length_pos k).ne'
  have hend := s.at_end k
  rw [hn, Nat.cast_succ, ← add_assoc] at hend
  rw [← hend, hx, hend, s.insert_start, hj n (by omega), grouped, hn, productTo]
  rfl

/-- Reconstruct the homogeneous variation inside a sampling interval. -/
def interpolate (A : ℤ → E →L[ℝ] E) (w : ℤ → E) (i : ℤ) : E :=
  s.productTo A (s.block i) (s.offset i) (w (s.block i))

theorem interpolate_start (A : ℤ → E →L[ℝ] E) (w : ℤ → E) (k : ℤ) :
    s.interpolate A w (s.start k) = w k := by
  obtain ⟨hb, ho⟩ := s.position k (s.length_pos k)
  simp only [Nat.cast_zero, add_zero] at hb ho
  rw [interpolate, hb, ho, productTo]
  rfl

theorem interpolate_solves {w : ℤ → E}
    (hw : ∀ k, w (k + 1) = s.grouped A k (w k)) (i : ℤ) :
    s.interpolate A w (i + 1) = A i (s.interpolate A w i) := by
  have hstep (k : ℤ) (n : ℕ) (hn : n ≤ s.length k) :
      s.interpolate A w (s.start k + n) = s.productTo A k n (w k) := by
    rcases lt_or_eq_of_le hn with hl | rfl
    · obtain ⟨hb, ho⟩ := s.position k hl
      rw [interpolate, hb, ho]
    · rw [s.at_end, interpolate_start, hw]
      rfl
  have hi := hstep (s.block i) (s.offset i + 1) (s.offset_lt i)
  rw [productTo, Nat.cast_add, Nat.cast_one, ← add_assoc, s.at_offset] at hi
  exact hi

theorem product_bound (hR : 1 ≤ R) (hA : ∀ i, ‖A i‖ ≤ R) (k : ℤ) (n : ℕ) :
    ‖s.productTo A k n‖ ≤ R ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, productTo]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [productTo, pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hA _) ih (norm_nonneg _) (zero_le_one.trans hR))

theorem interpolate_bound (hR : 1 ≤ R) (hA : ∀ i, ‖A i‖ ≤ R)
    (hN : ∀ k, s.length k ≤ N) {w : ℤ → E} {M : ℝ}
    (hw : ∀ k, ‖w k‖ ≤ M) (i : ℤ) :
    ‖s.interpolate A w i‖ ≤ R ^ N * M := by
  have h := (s.product_bound hR hA (s.block i) (s.offset i)).trans
    (pow_le_pow_right₀ hR ((s.offset_lt i).le.trans (hN _)))
  exact ContinuousLinearMap.le_of_opNorm_le_of_le _ h (hw _)

/-- The inverse norm at sampling times needs no loss, including when the
middle block is very long. The interpolated homogeneous solution need only
be bounded, with no prescribed bound. -/
theorem grouped_inverse (ha : HasInverse A (fun _ => 1) K) (hA : ∀ i, ‖A i‖ ≤ R)
    (hN : ∀ k, s.length k ≤ N) :
    HasInverse (s.grouped A) (fun _ => 1) K := by
  refine ⟨ha.nonneg, ?_⟩
  intro b M hb
  have hb' : ∀ i, ‖b i‖ ≤ M := by simpa using hb
  obtain ⟨x,hx,hM,_⟩ := ha.solve (s.insert b) M
    (by simpa using s.insert_bound hb')
  let y : ℤ → E := x ∘ s.start
  have hy (k : ℤ) : y (k+1) = s.grouped A k (y k) + b (k+1) := s.sample hx k
  have hMy (k : ℤ) : ‖y k‖ ≤ K * M := by simpa only [one_mul,y,Function.comp_apply] using hM (s.start k)
  refine ⟨y, hy, by simpa using hMy, ?_⟩
  rintro z hz ⟨L,hL⟩
  have hw (k : ℤ) : (z-y) (k+1) = s.grouped A k ((z-y) k) := by
    rw [Pi.sub_apply, Pi.sub_apply, hz, hy, map_sub, add_sub_add_right_eq_sub]
  have hwb (k : ℤ) : ‖(z-y) k‖ ≤ L + K * M := by
    exact (norm_sub_le _ _).trans (add_le_add (by simpa using hL k) (hMy k))
  have hR := le_max_left (1 : ℝ) R
  have hi := s.interpolate_bound hR (fun i => (hA i).trans (le_max_right _ _)) hN hwb
  have hu := ha.kernel (s.interpolate A (z-y)) ⟨_,hi⟩ (s.interpolate_solves hw)
  apply sub_eq_zero.mp
  funext k
  exact (s.interpolate_start A (z-y) k).symm.trans (congrFun hu (s.start k))

open Translated

variable {F : ℤ → E → E} {y : ℤ → E}

/-- The exact return, without any linearization of its intermediate steps. -/
def flights (F : ℤ → E → E) (k : ℤ) :=
  prefixMap (fun j => F (s.start k + j)) (s.length k)

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem flight_to (hy : ∀ i, y (i + 1) = F i (y i)) (k : ℤ) (n : ℕ) :
    prefixMap (fun j => F (s.start k + j)) n (y (s.start k)) = y (s.start k + n) := by
  induction n with
  | zero => simp [prefixMap]
  | succ n ih =>
    rw [prefixMap, Function.comp_apply, ih, Nat.cast_succ, ← add_assoc, hy]

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem flights_eq (hy : ∀ i, y (i + 1) = F i (y i)) (k : ℤ) :
    y (s.start (k+1)) = s.flights F k (y (s.start k)) := by
  rw [flights, s.flight_to hy, s.at_end]

theorem flight_to_derivative (hy : ∀ i, y (i + 1) = F i (y i))
    (hd : ∀ i, DifferentiableAt ℝ (F i) (y i)) (k : ℤ) (n : ℕ) :
    HasFDerivAt (prefixMap (fun j => F (s.start k + j)) n)
      (s.productTo (fun i => fderiv ℝ (F i) (y i)) k n) (y (s.start k)) := by
  induction n with
  | zero => exact hasFDerivAt_id _
  | succ n ih =>
    rw [prefixMap, productTo]
    exact HasFDerivAt.comp _ (by rw [s.flight_to hy]; exact (hd _).hasFDerivAt) ih

theorem grouped_derivative (hy : ∀ i, y (i + 1) = F i (y i))
    (hd : ∀ i, DifferentiableAt ℝ (F i) (y i)) (k : ℤ) :
    HasFDerivAt (s.flights F k) (s.grouped (fun i => fderiv ℝ (F i) (y i)) k)
      (y (s.start k)) :=
  s.flight_to_derivative hy hd k _

theorem sampled_inverse (hy : ∀ i, y (i + 1) = F i (y i))
    (hd : ∀ i, DifferentiableAt ℝ (F i) (y i))
    (ha : HasInverse (fun i => fderiv ℝ (F i) (y i)) (fun _ => 1) K)
    (hA : ∀ i, ‖fderiv ℝ (F i) (y i)‖ ≤ R) (hN : ∀ k, s.length k ≤ N) :
    HasInverse (fun k => fderiv ℝ (s.flights F k) (y (s.start k))) (fun _ => 1) K := by
  have hh := funext fun k => (s.grouped_derivative hy hd k).fderiv
  rw [hh]
  exact s.grouped_inverse ha hA hN

/-! ## One central cut between periodic returns -/

/-- Index zero is the departure for the central flight. -/
def cutStart (d : ℤ) (l m r : ℕ) (k : ℤ) : ℤ :=
  if k ≤ 0 then d + k * l else d + m + (k - 1) * r

def cutLength (l m r : ℕ) (k : ℤ) : ℕ :=
  if k < 0 then l else if k = 0 then m else r

theorem cutStart_next (d : ℤ) (l m r : ℕ) (k : ℤ) :
    cutStart d l m r (k+1) = cutStart d l m r k + cutLength l m r k := by
  rcases lt_trichotomy k 0 with h | rfl | h
  · simp only [cutStart, cutLength, ite_eq_left h,
      ite_eq_left h.le, ite_eq_left (show k + 1 ≤ 0 by omega)]
    ring
  · simp [cutStart,cutLength]
  · simp only [cutStart, cutLength, ite_eq_right h.not_ge, ite_eq_right h.ne',
      ite_eq_right h.not_gt, ite_eq_right (show ¬ k + 1 ≤ 0 by omega)]
    ring

variable {l m r : ℕ} (d : ℤ) (hl : 0 < l) (hm : 0 < m) (hr : 0 < r)

/-- The middle can be arbitrarily long. Positivity is needed only to ensure
strict increase, and no relation is imposed between the three lengths. -/
def cut (d : ℤ) (hl : 0 < l) (hm : 0 < m) (hr : 0 < r) : Partition where
  start := cutStart d l m r
  strict := by
    apply strictMono_int_of_lt_succ
    intro k
    rw [cutStart_next]
    have hp : 0 < cutLength l m r k := by
      unfold cutLength
      split_ifs <;> assumption
    exact lt_add_of_pos_right _ (by exact_mod_cast hp)

theorem cut_length (k : ℤ) :
    (cut d hl hm hr).length k = cutLength l m r k := by
  simp only [length, cut, cutStart_next, add_sub_cancel_left, Int.toNat_natCast]

theorem cut_max (k : ℤ) : (cut d hl hm hr).length k ≤ max l (max m r) := by
  rw [cut_length, cutLength]
  split_ifs <;> omega

@[simp] theorem cut_departure : (cut d hl hm hr).start 0 = d := by
  simp [cut, cutStart]

@[simp] theorem cut_arrival : (cut d hl hm hr).start 1 = d + m := by
  simp [cut, cutStart]

theorem cut_sampled_inverse (hy : ∀ i, y (i + 1) = F i (y i))
    (hd : ∀ i, DifferentiableAt ℝ (F i) (y i))
    (ha : HasInverse (fun i => fderiv ℝ (F i) (y i)) (fun _ => 1) K)
    (hA : ∀ i, ‖fderiv ℝ (F i) (y i)‖ ≤ R) :
    HasInverse (fun k => fderiv ℝ ((cut d hl hm hr).flights F k) (y (cutStart d l m r k)))
      (fun _ => 1) K :=
  (cut d hl hm hr).sampled_inverse hy hd ha hA (cut_max d hl hm hr)

end Kirchhoff.Slow.Matching.Partition
