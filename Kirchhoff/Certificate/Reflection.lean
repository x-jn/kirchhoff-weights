module

public import Kirchhoff.Certificate.Interval

@[expose] public section

/-!
# Extraction of a balanced coefficient

The extraction convention rounds to the nearest multiple of the place
value, breaking ties upwards, then takes a centred residue. A signed
shift discards the low places. Each sign branch uses only natural-number
operations to select the required bits of the result.
-/

namespace Kirchhoff.Certificate.Packed

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

def radix : ℤ := 2 ^ 512

def digit (z : ℤ) (k : ℕ) : ℤ :=
  (((2 * z + radix ^ k) / (2 * radix ^ k)) + radix / 2) % radix - radix / 2

def fromPos (n : ℕ) : ℤ :=
  Int.subNatNat (((n + (2 ^ 512 + 1)) >>> 1) &&& (2 ^ 512 - 1)) (2 ^ 511)

def fromNeg (n : ℕ) : ℤ :=
  Int.subNatNat (2 ^ 511 - 1) (((n + (2 ^ 512 - 1)) >>> 1) &&& (2 ^ 512 - 1))

/-- Decode the low word including the rounding bit. -/
def centered : ℤ → ℤ
  | .ofNat n => fromPos n
  | .negSucc n => fromNeg n

def extract (z : ℤ) (k : ℕ) : ℤ :=
  centered ((2 * z) >>> (512 * k))

theorem centered_eq (q : ℤ) : centered q = ((q + 1) / 2 + radix / 2) % radix - radix / 2 := by
  cases q with
  | ofNat n =>
    change fromPos n = _
    unfold fromPos
    rw [Int.subNatNat_eq_coe, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
    norm_num [radix]
    omega
  | negSucc n =>
    change fromNeg n = _
    unfold fromNeg
    rw [Int.subNatNat_eq_coe, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, Int.negSucc_eq]
    norm_num [radix]
    omega

theorem extract_eq_digit (z : ℤ) (k : ℕ) : extract z k = digit z k := by
  have hp : 0 < radix ^ k := pow_pos (show 0 < radix from by decide) k
  have he : ((2 ^ (512 * k) : ℕ) : ℤ) = radix ^ k := by
    rw [Int.natCast_pow, pow_mul]
    rfl
  rw [extract, centered_eq, Int.shiftRight_eq_div_pow, he, digit]
  have h := Int.add_mul_ediv_right (2 * z) 1 hp.ne'
  rw [one_mul] at h
  rw [← h, Int.ediv_ediv_of_nonneg hp.le, mul_comm (radix ^ k)]

def roundPos (n : ℕ) : ℤ :=
  Int.subNatNat (((n + (2 ^ 512 + 1)) >>> 197) &&& (2 ^ 316 - 1)) (2 ^ 315)

def roundNeg (n : ℕ) : ℤ :=
  Int.subNatNat (2 ^ 315 - 1) (((n + (2 ^ 512 - 1)) >>> 197) &&& (2 ^ 316 - 1))

/-- Decode and rescale from the convolution ticks directly. -/
def centeredRounded : ℤ → ℤ
  | .ofNat n => roundPos n
  | .negSucc n => roundNeg n

def extractRounded (z : ℤ) (k : ℕ) : ℤ :=
  centeredRounded ((2 * z) >>> (512 * k))

theorem centeredRounded_eq (q : ℤ) :
    centeredRounded q = (((q + 1) / 2 + radix / 2) % radix - radix / 2) / unit := by
  cases q with
  | ofNat n =>
    change roundPos n = _
    unfold roundPos
    rw [Int.subNatNat_eq_coe, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
    norm_num [radix, unit]
    omega
  | negSucc n =>
    change roundNeg n = _
    unfold roundNeg
    rw [Int.subNatNat_eq_coe, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, Int.negSucc_eq]
    norm_num [radix, unit]
    omega

theorem extractRounded_eq (z : ℤ) (k : ℕ) :
    extractRounded z k = digit z k / unit := by
  rw [← extract_eq_digit, extract, extractRounded, centeredRounded_eq, centered_eq]

/-- The literal reduction version performs the signed shift and the final
centring with a single case split on the sign of the packed product. -/
noncomputable def extractKernel (z : ℤ) (k : ℕ) : ℤ :=
  Int.rec
    (fun m => Int.subNatNat_k
      (Nat.land (Nat.shiftRight
       (Nat.add (Nat.shiftRight (Nat.mul 2 m) (Nat.mul 512 k)) (2 ^ 512 + 1)) 197)
       (2 ^ 316 - 1)) (2 ^ 315))
    (fun m => Int.subNatNat_k (2 ^ 315 - 1)
      (Nat.land (Nat.shiftRight
       (Nat.add (Nat.shiftRight (Nat.add (Nat.mul 2 m) 1) (Nat.mul 512 k)) (2 ^ 512 - 1)) 197)
       (2 ^ 316 - 1))) z

theorem extractKernel_eq (z : ℤ) (k : ℕ) : extractKernel z k = extractRounded z k := by
  cases z with
  | ofNat n =>
    simp only [extractKernel, Int.subNatNat_k_eq]
    rfl
  | negSucc n =>
    have hn : 2 * Int.negSucc n = Int.negSucc (2 * n + 1) := by
      simp only [Int.negSucc_eq, Int.natCast_add, Int.natCast_mul, Nat.cast_ofNat,
        Int.natCast_one]
      ring
    simp only [extractKernel, Int.subNatNat_k_eq, extractRounded, hn]
    rfl

end Kirchhoff.Certificate.Packed
