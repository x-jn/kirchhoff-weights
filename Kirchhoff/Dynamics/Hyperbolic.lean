module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Area-preserving cocycles on the plane

A periodic cocycle with trivial bounded kernel has a saddle monodromy.
For an arbitrary two-sided cocycle, the traces of the forward and backward
bounded variations intersect trivially under this same kernel condition.
Solvability for bounded forcing gives both lines, and weighted estimates
bound their angle and the decay of the corresponding linear variations.
-/

noncomputable section

namespace Kirchhoff.Hyperbolic

abbrev Plane := ℝ × ℝ

def e₁ : Plane := (1, 0)
def e₂ : Plane := (0, 1)

def wedge (x y : Plane) : ℝ := x.1 * y.2 - x.2 * y.1

/-- Preservation of the alternating form, hence also linearity. -/
def Area (M : Plane → Plane) : Prop := ∀ x y, wedge (M x) (M y) = wedge x y

def tr (M : Plane → Plane) : ℝ := (M e₁).1 + (M e₂).2

/-- Triviality of the kernel on bounded sequences. -/
def TrivialKernel (A : ℤ → Plane → Plane) : Prop :=
  ∀ z : ℤ → Plane, (∃ C : ℝ, ∀ n, ‖z n‖ ≤ C) →
    (∀ n, z (n+1) = A n (z n)) → z = 0

/-- Solvability for every bounded forcing. -/
def Surjective (A : ℤ → Plane → Plane) : Prop :=
  ∀ y : ℤ → Plane, (∃ C : ℝ, ∀ n, ‖y n‖ ≤ C) →
    ∃ z : ℤ → Plane, (∃ C : ℝ, ∀ n, ‖z n‖ ≤ C) ∧
      ∀ n, z (n+1) = A n (z n) + y (n+1)

/-- Stable and unstable multipliers and oriented eigenbasis. -/
def Saddle (M : Plane → Plane) : Prop :=
  ∃ (s u : Plane) (a b : ℝ), wedge s u = 1 ∧ a * b = 1 ∧
    |a| < 1 ∧ 1 < |b| ∧ M s = a • s ∧ M u = b • u

@[simp] theorem wedge_basis : wedge e₁ e₂ = 1 := by simp [wedge, e₁, e₂]

@[simp] theorem wedge_zero_left (y : Plane) : wedge 0 y = 0 := by simp [wedge]

@[simp] theorem wedge_zero_right (x : Plane) : wedge x 0 = 0 := by simp [wedge]

@[simp] theorem wedge_self (x : Plane) : wedge x x = 0 := by
  unfold wedge
  ring

theorem wedge_smul_left (r : ℝ) (x y : Plane) : wedge (r • x) y = r * wedge x y := by
  simp [wedge]
  ring

theorem wedge_smul_right (r : ℝ) (x y : Plane) : wedge x (r • y) = r * wedge x y := by
  simp [wedge]
  ring

theorem wedge_sub_left (x y z : Plane) : wedge (x - y) z = wedge x z - wedge y z := by
  simp [wedge]
  ring

theorem wedge_swap (x y : Plane) : wedge x y = -wedge y x := by unfold wedge; ring

theorem wedge_add_right (x y z : Plane) : wedge x (y + z) = wedge x y + wedge x z := by
  simp [wedge]
  ring

theorem wedge_sub_right (x y z : Plane) : wedge x (y - z) = wedge x y - wedge x z := by
  simp [wedge]
  ring

theorem wedge_decomp (x y z : Plane) :
    wedge x y • z = wedge z y • x + wedge x z • y := by
  ext <;> simp [wedge] <;> ring

theorem wedge_eq_zero {x y : Plane} (hx : x ≠ 0) (h : wedge x y = 0) :
    ∃ c : ℝ, y = c • x := by
  let v : Plane := (-x.2, x.1)
  have hv : wedge x v ≠ 0 := by
    by_contra he
    have eq : x.1 * x.1 - x.2 * -x.2 = 0 := he
    have h1 : x.1 = 0 := by nlinarith [sq_nonneg x.2]
    have h2 : x.2 = 0 := by nlinarith [sq_nonneg x.1]
    exact hx (Prod.ext h1 h2)
  refine ⟨wedge y v / wedge x v, ?_⟩
  apply smul_right_injective Plane hv
  dsimp only
  rw [wedge_decomp x v y, h, zero_smul, add_zero, smul_smul, mul_div_cancel₀ _ hv]

theorem wedge_le (x y : Plane) : |wedge x y| ≤ 2 * ‖x‖ * ‖y‖ := by
  have h₁ := mul_le_mul (norm_fst_le x) (norm_snd_le y) (norm_nonneg _) (norm_nonneg _)
  have h₂ := mul_le_mul (norm_snd_le x) (norm_fst_le y) (norm_nonneg _) (norm_nonneg _)
  simp only [Real.norm_eq_abs] at h₁ h₂
  unfold wedge
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul]
  linarith

theorem area_of_det {a b c d : ℝ} (h : a * d - b * c = 1) :
    Area (fun x => (a * x.1 + b * x.2, c * x.1 + d * x.2)) := by
  intro x y
  simp only [wedge]
  linear_combination (x.1 * y.2 - x.2 * y.1) * h

namespace Area

variable {M : Plane → Plane}

theorem expansion (h : Area M) (x : Plane) : M x = x.1 • M e₁ + x.2 • M e₂ := by
  have eq := wedge_decomp (M e₁) (M e₂) (M x)
  rw [h, h, h, wedge_basis] at eq
  simpa [wedge, e₁, e₂] using eq

theorem zero (h : Area M) : M 0 = 0 := by simpa using h.expansion 0

theorem smul (h : Area M) (r : ℝ) (x : Plane) : M (r • x) = r • M x := by
  rw [h.expansion (r • x), h.expansion x]
  simp [smul_add, smul_smul]

theorem sub (h : Area M) (x y : Plane) : M (x-y) = M x - M y := by
  rw [h.expansion (x-y), h.expansion x, h.expansion y]
  simp only [Prod.fst_sub, Prod.snd_sub, sub_smul]
  abel

theorem add (h : Area M) (x y : Plane) : M (x+y) = M x + M y := by
  rw [h.expansion (x+y), h.expansion x, h.expansion y]
  simp only [Prod.fst_add, Prod.snd_add, add_smul]
  abel

theorem inj (h : Area M) : Function.Injective M := by
  intro x y eq
  have a := h x e₂
  have b := h e₁ x
  rw [eq, h] at a b
  exact Prod.ext (by simpa [wedge, e₂] using a.symm) (by simpa [wedge, e₁] using b.symm)

theorem bound (h : Area M) (x : Plane) :
    ‖M x‖ ≤ ‖x‖ * (‖M e₁‖ + ‖M e₂‖) := by
  rw [h.expansion x, mul_add]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul]
  exact add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le x) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (norm_snd_le x) (norm_nonneg _))

/-- The characteristic identity in dimension two. -/
theorem cayley (h : Area M) (x : Plane) : M (M x) = tr M • M x - x := by
  have hdet := (h e₁ e₂).trans wedge_basis
  unfold wedge at hdet
  rw [h.expansion (M x), h.expansion x]
  ext <;> simp [tr]
  · linear_combination -x.1 * hdet
  · linear_combination -x.2 * hdet

end Area

private theorem e₁_ne : e₁ ≠ 0 := by simp [e₁]

/-- Elliptic and parabolic cases both yield a nonzero bounded orbit.
The cosine recurrence avoids any choice of complex eigenbasis. -/
theorem Area.bounded_orbit {M : Plane → Plane} (h : Area M) (ht : |tr M| ≤ 2) :
    ∃ z : ℤ → Plane, (∃ C : ℝ, ∀ n, ‖z n‖ ≤ C) ∧
      (∀ n, z (n+1) = M (z n)) ∧ z 0 ≠ 0 := by
  let t := tr M / 2
  by_cases hv : M e₁ = t • e₁
  · have eq := h.cayley e₁
    rw [hv, h.smul, hv, smul_smul, smul_smul] at eq
    have heq := congrArg Prod.fst eq
    simp [e₁] at heq
    have hsq : t ^ 2 = 1 ^ 2 := by
      have : tr M = 2 * t := by dsimp [t]; ring
      rw [this] at heq
      nlinarith
    have ha : |t| = 1 := (abs_eq zero_le_one).mpr (sq_eq_sq_iff_eq_or_eq_neg.mp hsq)
    have hn : t ≠ 0 := by intro he; simp [he] at ha
    refine ⟨fun n => t ^ n • e₁, ⟨‖e₁‖, ?_⟩, ?_, ?_⟩
    · intro n
      simp [norm_smul, Real.norm_eq_abs, ha]
    · intro n
      dsimp only
      rw [zpow_add₀ hn, zpow_one, h.smul, hv, smul_smul]
    · simpa using e₁_ne
  · let θ := Real.arccos t
    have ht' := abs_le.mp ht
    have hc : Real.cos θ = t := Real.cos_arccos
      (by dsimp [t]; linarith) (by dsimp [t]; linarith)
    let c : ℤ → ℝ := fun n => Real.cos (n * θ)
    have rec' (n : ℤ) : c (n+1) = c n * tr M - c (n-1) := by
      simp only [c, Int.cast_add, Int.cast_one, Int.cast_sub, add_mul, sub_mul, one_mul,
        Real.cos_add, Real.cos_sub, hc]
      dsimp [t]
      ring
    have hnorm (n : ℤ) (x : Plane) : ‖c n • x‖ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg x) (Real.abs_cos_le_one _)
    refine ⟨fun n => c n • M e₁ - c (n-1) • e₁, ⟨‖M e₁‖ + ‖e₁‖, ?_⟩, ?_, ?_⟩
    · intro n
      exact (norm_sub_le _ _).trans (add_le_add (hnorm n _) (hnorm (n-1) _))
    · intro n
      dsimp only
      rw [rec', add_sub_cancel_right, h.sub, h.smul, h.smul, h.cayley,
        sub_smul, smul_sub, smul_smul]
      abel
    · simpa [c, hc, sub_eq_zero] using hv

theorem Area.eigenvector {M : Plane → Plane} (h : Area M) {a b : ℝ}
    (hp : a * b = 1) (ht : a + b = tr M) :
    ∃ v : Plane, v ≠ 0 ∧ M v = a • v := by
  have aux (x : Plane) (hx : M x ≠ b • x) :
      ∃ v : Plane, v ≠ 0 ∧ M v = a • v := by
    refine ⟨M x - b • x, sub_ne_zero.mpr hx, ?_⟩
    rw [h.sub, h.smul, h.cayley, ← ht, add_smul, smul_sub, smul_smul, hp, one_smul]
    abel
  by_cases h₁ : M e₁ = b • e₁
  · by_cases h₂ : M e₂ = b • e₂
    · unfold tr at ht
      rw [h₁, h₂] at ht
      simp [e₁, e₂] at ht
      have he : a = b := by linarith
      exact ⟨e₁, e₁_ne, he.symm ▸ h₁⟩
    · exact aux e₂ h₂
  · exact aux e₁ h₁

theorem Area.saddle_of_roots {M : Plane → Plane} (h : Area M) {a b : ℝ}
    (hp : a * b = 1) (ht : a + b = tr M) (hb : 1 < |b|) : Saddle M := by
  have ha : |a| < 1 := by
    apply lt_of_mul_lt_mul_right _ (abs_nonneg b)
    rw [← abs_mul, hp, abs_one, one_mul]
    exact hb
  obtain ⟨s, hs, es⟩ := h.eigenvector hp ht
  obtain ⟨u, hu, eu⟩ := h.eigenvector ((mul_comm b a).trans hp) ((add_comm b a).trans ht)
  have hw : wedge s u ≠ 0 := by
    intro hw
    obtain ⟨c, hc⟩ := wedge_eq_zero hs hw
    have ee : M u = a • u := by rw [hc, h.smul, es, smul_comm]
    have he : a = b := smul_left_injective ℝ hu (ee.symm.trans eu)
    rw [he] at ha
    exact lt_asymm ha hb
  refine ⟨s, (wedge s u)⁻¹ • u, a, b, ?_, hp, ha, hb, es, ?_⟩
  · rw [wedge_smul_right, inv_mul_cancel₀ hw]
  · rw [h.smul, eu, smul_comm]

theorem Area.saddle_of_trace {M : Plane → Plane} (h : Area M) (ht : 2 < |tr M|) :
    Saddle M := by
  let t := tr M / 2
  have hdis : 0 < t ^ 2 - 1 := by
    rcases lt_abs.mp ht with h₁ | h₂
    · have : 1 < t := by dsimp [t]; linarith
      nlinarith
    · have : t < -1 := by dsimp [t]; linarith
      nlinarith
  let d := Real.sqrt (t ^ 2 - 1)
  have hd : 0 < d := Real.sqrt_pos.mpr hdis
  have he : d ^ 2 = t ^ 2 - 1 := Real.sq_sqrt hdis.le
  have ht' : 2 * t = tr M := by dsimp [t]; ring
  rcases lt_abs.mp ht with h₁ | h₂
  · exact h.saddle_of_roots (a := t - d) (b := t + d) (by nlinarith)
      (by linarith) (lt_abs.mpr (.inl (by linarith)))
  · exact h.saddle_of_roots (a := t + d) (b := t - d) (by nlinarith)
      (by linarith) (lt_abs.mpr (.inr (by linarith)))

theorem Area.saddle {M : Plane → Plane} (h : Area M)
    (hk : TrivialKernel (fun _ => M)) : Saddle M := by
  apply h.saddle_of_trace
  by_contra! ht
  obtain ⟨z, hb, hz, hne⟩ := h.bounded_orbit ht
  exact hne (congrFun (hk z hb hz) 0)

theorem Area.iterate_eigenvector {M : Plane → Plane} (h : Area M) {v : Plane}
    {a : ℝ} (hv : M v = a • v) (n : ℕ) : M^[n] v = a ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, h.smul, hv, smul_smul, pow_succ]

/-- Restoring the physical signs by any positive number of repetitions
does not change the stable and unstable eigenlines. -/
theorem Saddle.iterate {M : Plane → Plane} (hs : Saddle M) (h : Area M)
    {n : ℕ} (hn : 0 < n) : Saddle M^[n] := by
  obtain ⟨s, u, a, b, hw, hp, ha, hb, es, eu⟩ := hs
  refine ⟨s, u, a ^ n, b ^ n, hw, ?_, ?_, ?_, h.iterate_eigenvector es n,
    h.iterate_eigenvector eu n⟩
  · rw [← mul_pow, hp, one_pow]
  · rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg a) ha hn.ne'
  · rw [abs_pow]
    exact one_lt_pow₀ hb hn.ne'

/-- A segment of a prescribed itinerary, starting at node zero. -/
def advance (A : ℤ → Plane → Plane) : ℕ → Plane → Plane
  | 0 => id
  | n + 1 => A n ∘ advance A n

theorem area_advance {A : ℤ → Plane → Plane} (h : ∀ n, Area (A n)) (k : ℕ) :
    Area (advance A k) := by
  induction k with
  | zero => intro x y; rfl
  | succ k ih =>
    intro x y
    exact (h k _ _).trans (ih x y)

/-- Fill in every intermediate step between successive period samples. -/
def fill (A : ℤ → Plane → Plane) (p : ℕ) (z : ℤ → Plane) (n : ℤ) : Plane :=
  advance A (n % p).toNat (z (n / p))

theorem fill_sample {A : ℤ → Plane → Plane} {p : ℕ} {z : ℤ → Plane}
    (r : ℕ) (hr : r < p) (q : ℤ) :
    fill A p z (r + q * p) = advance A r (z q) := by
  have hr' : (r : ℤ) < p := by exact_mod_cast hr
  have hp' : (p : ℤ) ≠ 0 := by omega
  unfold fill
  rw [Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ hp',
    Int.emod_eq_of_lt (Int.natCast_nonneg r) hr', Int.ediv_eq_zero_of_lt
      (Int.natCast_nonneg r) hr', Int.toNat_natCast, zero_add]

theorem fill_bound {A : ℤ → Plane → Plane} (h : ∀ n, Area (A n))
    {p : ℕ} (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℤ → Plane) (n : ℤ), ‖fill A p z n‖ ≤ ‖z (n / p)‖ * C := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  let f : Fin p → ℝ := fun r => ‖advance A r.val e₁‖ + ‖advance A r.val e₂‖
  obtain ⟨C, hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun z n => ?_⟩
  have hr : (n % p).toNat < p :=
    (Int.toNat_lt (Int.emod_nonneg _ hp'.ne')).mpr (Int.emod_lt_of_pos _ hp')
  apply ((area_advance h _).bound _).trans
  exact mul_le_mul_of_nonneg_left
    (le_max_of_le_left (hC (Set.mem_range_self (f := f) ⟨_, hr⟩))) (norm_nonneg _)

theorem fill_step {A : ℤ → Plane → Plane} {p : ℕ} (hp : 0 < p)
    (hper : Function.Periodic A (p : ℤ)) {z : ℤ → Plane}
    (hz : ∀ n, z (n+1) = advance A p (z n)) (n : ℤ) :
    fill A p z (n+1) = A n (fill A p z n) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  let v := fill A p z
  have step (r : ℕ) (hr : r < p) (q : ℤ) :
      v (r + q * p + 1) = A (r + q * p) (v (r + q * p)) := by
    have hae : A (r + q * p) = A r := by simpa using hper.int_mul q r
    dsimp only [v]
    rw [fill_sample r hr q, hae]
    change fill A p z (r + q * p + 1) = advance A (r+1) (z q)
    rcases (Nat.succ_le_of_lt hr).eq_or_lt with he | hl
    · have eq : (r : ℤ) + q * p + 1 = (↑(0 : ℕ) : ℤ) + (q+1) * p := by
        have e : (r : ℤ) + 1 = p := by exact_mod_cast he
        push_cast
        rw [add_mul, one_mul]
        omega
      change r + 1 = p at he
      rw [eq, fill_sample 0 hp (q+1), he, hz]
      rfl
    · rw [show (r : ℤ) + q * p + 1 = ↑(r+1 : ℕ) + q * p by push_cast; ring]
      exact fill_sample (r+1) hl q
  have hr : (n % p).toNat < p :=
    (Int.toNat_lt (Int.emod_nonneg _ hp'.ne')).mpr (Int.emod_lt_of_pos _ hp')
  simpa only [Int.toNat_of_nonneg (Int.emod_nonneg n hp'.ne'), Int.emod_add_ediv_mul]
    using step _ hr (n / p)

/-- A bounded orbit of the period map can be filled in by the finitely many
partial products. Integer Euclidean division works on both tails. -/
theorem TrivialKernel.monodromy {A : ℤ → Plane → Plane} (hk : TrivialKernel A)
    (h : ∀ n, Area (A n)) {p : ℕ} (hp : 0 < p) (hper : Function.Periodic A (p : ℤ)) :
    TrivialKernel (fun _ => advance A p) := by
  intro z hbounded hz
  obtain ⟨B, hB⟩ := hbounded
  obtain ⟨C, hC, hc⟩ := fill_bound h hp
  have hv : fill A p z = 0 := by
    apply hk _ _ (fill_step hp hper hz)
    exact ⟨B * C, fun n => (hc z n).trans (mul_le_mul_of_nonneg_right (hB _) hC)⟩
  funext q
  simpa [hv, advance] using (fill_sample (A := A) (z := z) 0 hp q).symm

theorem periodic_saddle {A : ℤ → Plane → Plane} (h : ∀ n, Area (A n))
    (hk : TrivialKernel A) {p : ℕ} (hp : 0 < p) (hper : Function.Periodic A (p : ℤ)) :
    Saddle (advance A p) :=
  (area_advance h p).saddle (hk.monodromy h hp hper)

/-! ## Half-line traces at a join -/

/-- The unused half of the bounded sequence may be set to zero. -/
def Forward (A : ℤ → Plane → Plane) (k : ℤ) (v : Plane) : Prop :=
  ∃ z : ℤ → Plane, z k = v ∧ (∃ C : ℝ, ∀ n, ‖z n‖ ≤ C) ∧
    ∀ n, k ≤ n → z (n+1) = A n (z n)

/-- A backward bounded variation through the specified vector at the join. -/
def Backward (A : ℤ → Plane → Plane) (k : ℤ) (v : Plane) : Prop :=
  ∃ z : ℤ → Plane, z k = v ∧ (∃ C : ℝ, ∀ n, ‖z n‖ ≤ C) ∧
    ∀ n, n < k → z (n+1) = A n (z n)

variable {A : ℤ → Plane → Plane} {k : ℤ} {s u : Plane}

theorem Forward.of_half {z : ℤ → Plane} {B : ℝ}
    (hb : ∀ n, k ≤ n → ‖z n‖ ≤ B) (hz : ∀ n, k ≤ n → z (n+1) = A n (z n)) :
    Forward A k (z k) := by
  refine ⟨fun n => if k ≤ n then z n else 0, by simp, ⟨B, ?_⟩, ?_⟩
  · intro n
    by_cases hn : k ≤ n
    · simpa [hn] using hb n hn
    · simpa [hn] using (norm_nonneg _).trans (hb k le_rfl)
  · intro n hn
    have hn' : k ≤ n + 1 := by omega
    simp [hn, hn', hz n hn]

theorem Backward.of_half {z : ℤ → Plane} {B : ℝ}
    (hb : ∀ n, n ≤ k → ‖z n‖ ≤ B) (hz : ∀ n, n < k → z (n+1) = A n (z n)) :
    Backward A k (z k) := by
  refine ⟨fun n => if n ≤ k then z n else 0, by simp, ⟨B, ?_⟩, ?_⟩
  · intro n
    by_cases hn : n ≤ k
    · simpa [hn] using hb n hn
    · simpa [hn] using (norm_nonneg _).trans (hb k le_rfl)
  · intro n hn
    have hn' : n + 1 ≤ k := by omega
    simp [hn.le, hn', hz n hn]

theorem Forward.smul (hs : Forward A k s) (h : ∀ n, Area (A n)) (c : ℝ) :
    Forward A k (c • s) := by
  obtain ⟨z, rfl, ⟨B, hb⟩, hz⟩ := hs
  refine ⟨fun n => c • z n, rfl, ⟨‖c‖ * B, ?_⟩, ?_⟩
  · intro n
    simpa only [norm_smul] using mul_le_mul_of_nonneg_left (hb n) (norm_nonneg c)
  · intro n hn
    simp only [hz n hn, (h n).smul]

theorem Backward.smul (hu : Backward A k u) (h : ∀ n, Area (A n)) (c : ℝ) :
    Backward A k (c • u) := by
  obtain ⟨z, rfl, ⟨B, hb⟩, hz⟩ := hu
  refine ⟨fun n => c • z n, rfl, ⟨‖c‖ * B, ?_⟩, ?_⟩
  · intro n
    simpa only [norm_smul] using mul_le_mul_of_nonneg_left (hb n) (norm_nonneg c)
  · intro n hn
    simp only [hz n hn, (h n).smul]

theorem TrivialKernel.inter (hk : TrivialKernel A)
    (hs : Forward A k s) (hu : Backward A k s) : s = 0 := by
  obtain ⟨x, hxk, ⟨B, hx⟩, ex⟩ := hs
  obtain ⟨y, hyk, ⟨C, hy⟩, ey⟩ := hu
  let z : ℤ → Plane := fun n => if k ≤ n then x n else y n
  have hright (n : ℤ) (hn : k ≤ n) : z n = x n := ite_eq_left hn
  have hleft (n : ℤ) (hn : n ≤ k) : z n = y n := by
    rcases hn.eq_or_lt with rfl | hl
    · exact (hright n le_rfl).trans (hxk.trans hyk.symm)
    · exact ite_eq_right (not_le.mpr hl)
  have hb (n : ℤ) : ‖z n‖ ≤ max B C := by
    rcases le_total k n with hn | hn
    · rw [hright n hn]
      exact le_max_of_le_left (hx n)
    · rw [hleft n hn]
      exact le_max_of_le_right (hy n)
  have hz (n : ℤ) : z (n+1) = A n (z n) := by
    rcases le_or_gt k n with hn | hn
    · rw [hright n hn, hright (n+1) (by omega), ex n hn]
    · rw [hleft n hn.le, hleft (n+1) (by omega), ey n hn]
  exact hxk.symm.trans ((hright k le_rfl).symm.trans (congrFun (hk z ⟨_, hb⟩ hz) k))

/-- In a two-dimensional section, a tangency of the two nonzero directions
would give a nonzero bounded full variation. -/
theorem transverse (h : ∀ n, Area (A n)) (hk : TrivialKernel A)
    (hs : Forward A k s) (hu : Backward A k u) (hs₀ : s ≠ 0) (hu₀ : u ≠ 0) :
    wedge s u ≠ 0 := by
  intro hw
  obtain ⟨c, rfl⟩ := wedge_eq_zero hs₀ hw
  exact hu₀ (hk.inter (hs.smul h c) hu)

theorem trivialKernel_iff_transverse (h : ∀ n, Area (A n)) (k : ℤ) :
    TrivialKernel A ↔ ∀ s u, Forward A k s → Backward A k u →
      s ≠ 0 → u ≠ 0 → wedge s u ≠ 0 := by
  refine ⟨fun hk _ _ => transverse h hk, ?_⟩
  intro ht z hb hz
  have hk : z k = 0 := by
    by_contra hn
    exact ht _ _ ⟨z, rfl, hb, fun n _ => hz n⟩
      ⟨z, rfl, hb, fun n _ => hz n⟩ hn hn (wedge_self _)
  have hall (i : ℤ) : z (k+i) = 0 := by
    induction i using Int.induction_on with
    | zero => simpa using hk
    | succ i ih => rw [← add_assoc, hz, ih, (h _).zero]
    | pred i ih =>
      apply (h (k + (-↑i - 1))).inj
      rw [← hz, (h _).zero, show k + (-↑i - 1) + 1 = k + -↑i by omega, ih]
  funext n
  simpa using hall (n-k)

/-- A bounded trajectory cannot accumulate a nonzero constant drift. -/
private theorem bounded_drift (w : ℕ → ℝ) {d B : ℝ} (hw : ∀ n, |w n| ≤ B)
    (hd : ∀ n, w (n+1) = w n + d) : d = 0 := by
  have eq (n : ℕ) : w n - w 0 = n * d := by
    induction n with
    | zero => simp
    | succ n ih => rw [hd, Nat.cast_succ]; linarith
  by_contra hn
  obtain ⟨n, hn'⟩ := exists_nat_gt ((B + B) / |d|)
  have he := (abs_sub (w n) (w 0)).trans (add_le_add (hw n) (hw 0))
  rw [eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at he
  exact not_lt.mpr he ((div_lt_iff₀ (abs_pos.mpr hn)).mp hn')

private theorem wedge_bounded {x z : ℤ → Plane} {B C : ℝ}
    (hx : ∀ n, ‖x n‖ ≤ B) (hz : ∀ n, ‖z n‖ ≤ C) (n : ℤ) :
    |wedge (x n) (z n)| ≤ 2 * B * C := by
  apply (wedge_le _ _).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hx n) (by norm_num)) (hz n)
    (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans (hx n)))

/-- Pairing a bounded variation with a bounded solution forced by a second
variation would accumulate their preserved area at every step. -/
theorem Surjective.forward_isotropic (hi : Surjective A) (h : ∀ n, Area (A n))
    (hs : Forward A k s) (hu : Forward A k u) : wedge s u = 0 := by
  obtain ⟨x, rfl, ⟨B, hx⟩, ex⟩ := hs
  obtain ⟨y, rfl, hy, ey⟩ := hu
  obtain ⟨z, ⟨C, hz⟩, ez⟩ := hi y hy
  have constant (m : ℕ) : wedge (x (k+m)) (y (k+m)) = wedge (x k) (y k) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc, ex _ (by omega), ey _ (by omega), h]
      exact ih
  apply bounded_drift (fun m => wedge (x (k+m)) (z (k+m)))
    (fun _ => wedge_bounded hx hz _)
  intro n
  have c := constant (n+1)
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at c ⊢
  rw [ez, wedge_add_right, c, ex _ (by omega), h]

theorem Surjective.backward_isotropic (hi : Surjective A) (h : ∀ n, Area (A n))
    (hs : Backward A k s) (hu : Backward A k u) : wedge s u = 0 := by
  obtain ⟨x, rfl, ⟨B, hx⟩, ex⟩ := hs
  obtain ⟨y, rfl, hy, ey⟩ := hu
  obtain ⟨z, ⟨C, hz⟩, ez⟩ := hi y hy
  have constant (m : ℕ) : wedge (x (k-m)) (y (k-m)) = wedge (x k) (y k) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have he : k - (↑(m+1 : ℕ) : ℤ) + 1 = k - ↑m := by omega
      rw [← he, ex _ (by omega), ey _ (by omega), h] at ih
      exact ih
  apply neg_eq_zero.mp
  apply bounded_drift (fun m => wedge (x (k-m)) (z (k-m)))
    (fun _ => wedge_bounded hx hz _)
  intro n
  let i := k - (↑(n+1 : ℕ) : ℤ)
  have he : i + 1 = k - ↑n := by dsimp [i]; omega
  have hl : i < k := by dsimp [i]; omega
  have step : wedge (x (i+1)) (z (i+1)) = wedge (x i) (z i) + wedge (x k) (y k) := by
    rw [ez, wedge_add_right, ex i hl, h, ← ex i hl, he, constant]
  rw [he] at step
  rw [step]
  abel

/-- The jump at an impulse is exactly the difference of two bounded traces. -/
theorem impulse_traces {z y : ℤ → Plane} (hy : ∀ n, n ≠ k → y n = 0)
    (hb : ∃ B : ℝ, ∀ n, ‖z n‖ ≤ B) (hz : ∀ n, z (n+1) = A n (z n) + y (n+1)) :
    Forward A k (z k) ∧ Backward A k (z k - y k) := by
  obtain ⟨B, hb⟩ := hb
  refine ⟨⟨z, rfl, ⟨B, hb⟩, ?_⟩,
    ⟨fun n => z n - y n, rfl, ⟨B + ‖y k‖, ?_⟩, ?_⟩⟩
  · intro n hn
    rw [hz, hy _ (by omega), add_zero]
  · intro n
    apply (norm_sub_le _ _).trans
    apply add_le_add (hb n)
    by_cases hn : n = k
    · rw [hn]
    · rw [hy n hn, norm_zero]
      exact norm_nonneg _
  · intro n hn
    dsimp only
    rw [hz, add_sub_cancel_right, hy n hn.ne, sub_zero]

/-- A single impulse realizes any vector at the join as a difference between
a forward bounded trace and a backward bounded trace. -/
theorem Surjective.impulse (hi : Surjective A) (k : ℤ) (v : Plane) :
    ∃ s u : Plane, Forward A k s ∧ Backward A k u ∧ s - u = v := by
  let y : ℤ → Plane := fun n => if n = k then v else 0
  have hy (n : ℤ) : ‖y n‖ ≤ ‖v‖ := by
    by_cases hn : n = k <;> simp [y, hn, norm_nonneg]
  obtain ⟨z, hb, hz⟩ := hi y ⟨_, hy⟩
  obtain ⟨hs, hu⟩ := impulse_traces (k := k) (fun _ hn => ite_eq_right hn) hb hz
  exact ⟨_, _, hs, hu, by simp⟩

/-- Both spaces of bounded traces are genuine lines. The second column is
normalized so the change of basis has determinant one. -/
def Splitting (A : ℤ → Plane → Plane) (k : ℤ) : Prop :=
  ∃ s u : Plane, wedge s u = 1 ∧
    (∀ v : Plane, Forward A k v ↔ ∃ c : ℝ, v = c • s) ∧
    (∀ v : Plane, Backward A k v ↔ ∃ c : ℝ, v = c • u)

theorem Surjective.splitting (hi : Surjective A) (h : ∀ n, Area (A n)) (k : ℤ) :
    Splitting A k := by
  obtain ⟨s₁, u₁, hs₁, hu₁, he₁⟩ := hi.impulse k e₁
  obtain ⟨s₂, u₂, hs₂, hu₂, he₂⟩ := hi.impulse k e₂
  have he : wedge (s₁ - u₁) (s₂ - u₂) = 1 := by rw [he₁, he₂, wedge_basis]
  rw [wedge_sub_left, wedge_sub_right, wedge_sub_right, hi.forward_isotropic h hs₁ hs₂,
    hi.backward_isotropic h hu₁ hu₂, wedge_swap u₁ s₂] at he
  have pair : ∃ s u : Plane, Forward A k s ∧ Backward A k u ∧ wedge s u ≠ 0 := by
    by_cases hw : wedge s₁ u₂ = 0
    · exact ⟨s₂, u₁, hs₂, hu₁, by linarith⟩
    · exact ⟨s₁, u₂, hs₁, hu₂, hw⟩
  obtain ⟨s, u, hs, hu, hw⟩ := pair
  let u' := (wedge s u)⁻¹ • u
  have he' : wedge s u' = 1 := by dsimp [u']; rw [wedge_smul_right, inv_mul_cancel₀ hw]
  have hs₀ : s ≠ 0 := by intro hs₀; simp [hs₀] at he'
  have hu₀ : u' ≠ 0 := by intro hu₀; simp [hu₀] at he'
  have hu' : Backward A k u' := hu.smul h _
  refine ⟨s, u', he', ?_, ?_⟩
  · intro v
    constructor
    · intro hv
      exact wedge_eq_zero hs₀ (hi.forward_isotropic h hs hv)
    · rintro ⟨c, rfl⟩
      exact hs.smul h c
  · intro v
    constructor
    · intro hv
      exact wedge_eq_zero hu₀ (hi.backward_isotropic h hu' hv)
    · rintro ⟨c, rfl⟩
      exact hu'.smul h c

theorem Splitting.trivialKernel (hsplit : Splitting A k) (h : ∀ n, Area (A n)) :
    TrivialKernel A := by
  obtain ⟨s, u, hw, hs, hu⟩ := hsplit
  apply (trivialKernel_iff_transverse h k).mpr
  intro x y hx hy hxn hyn
  obtain ⟨a, rfl⟩ := (hs x).mp hx
  obtain ⟨b, rfl⟩ := (hu y).mp hy
  have ha : a ≠ 0 := by intro he; simp [he] at hxn
  have hb : b ≠ 0 := by intro he; simp [he] at hyn
  rw [wedge_smul_left, wedge_smul_right, hw, mul_one]
  exact mul_ne_zero ha hb

/-! ## Quantitative transversality and decay -/

/-- The estimate obtained by centering the weighted inverse at the output
index and applying it to a single impulse at the join. -/
def ImpulseBound (A : ℤ → Plane → Plane) (k : ℤ) (K r : ℝ) : Prop :=
  ∀ y : ℤ → Plane, (∀ n, n ≠ k → y n = 0) →
    ∃ z : ℤ → Plane, (∃ B : ℝ, ∀ n, ‖z n‖ ≤ B) ∧
      (∀ n, z (n+1) = A n (z n) + y (n+1)) ∧
      ∀ n : ℤ, ‖z n‖ ≤ K * (Real.exp (-r * |(k : ℝ) - n|) * ‖y k‖)

variable {K r : ℝ}

/-- The estimate transfers to any bounded solution by uniqueness. -/
theorem ImpulseBound.estimate (hl : ImpulseBound A k K r) (h : ∀ n, Area (A n))
    (hk : TrivialKernel A) {y z : ℤ → Plane} (hy : ∀ n, n ≠ k → y n = 0)
    (hb : ∃ B : ℝ, ∀ n, ‖z n‖ ≤ B) (hz : ∀ n, z (n+1) = A n (z n) + y (n+1)) :
    ∀ n : ℤ, ‖z n‖ ≤ K * (Real.exp (-r * |(k : ℝ) - n|) * ‖y k‖) := by
  obtain ⟨x, ⟨C, hx⟩, ex, hbound⟩ := hl y hy
  obtain ⟨B, hb⟩ := hb
  have he : z - x = 0 := by
    apply hk _ ⟨B + C, fun n => (norm_sub_le _ _).trans (add_le_add (hb n) (hx n))⟩
    intro n
    rw [hz, ex, (h n).sub, add_sub_add_right_eq_sub]
  rw [sub_eq_zero.mp he]
  exact hbound

/-- Cutting off a forward variation just before the join produces a single
impulse equal to its initial vector. -/
theorem ImpulseBound.forward_decay (hl : ImpulseBound A k K r)
    (h : ∀ n, Area (A n)) (hk : TrivialKernel A) {x : ℤ → Plane} {B : ℝ}
    (hb : ∀ n, k ≤ n → ‖x n‖ ≤ B) (hx : ∀ n, k ≤ n → x (n+1) = A n (x n)) :
    ∀ n : ℤ, k ≤ n → ‖x n‖ ≤ K * (Real.exp (-r * |(k : ℝ) - n|) * ‖x k‖) := by
  let z : ℤ → Plane := fun n => if k ≤ n then x n else 0
  let y : ℤ → Plane := fun n => if n = k then x k else 0
  have hbound (n : ℤ) : ‖z n‖ ≤ B := by
    by_cases hn : k ≤ n
    · simpa [z, hn] using hb n hn
    · simpa [z, hn] using (norm_nonneg _).trans (hb k le_rfl)
  have hz (n : ℤ) : z (n+1) = A n (z n) + y (n+1) := by
    rcases lt_trichotomy (n+1) k with hn | hn | hn
    · simp [z, y, hn.ne, not_le.mpr hn, show ¬ k ≤ n by omega, (h n).zero]
    · simp [z, y, hn, show ¬ k ≤ n by omega, (h n).zero]
    · have hn' : k ≤ n := by omega
      simp [z, y, hn.ne', hn.le, hn', hx n hn']
  intro n hn
  simpa [y, z, hn] using hl.estimate h hk (y := y) (fun _ hnk => ite_eq_right hnk)
    ⟨_, hbound⟩ hz n

/-- On the backward ray, set the value at the join to zero. The only impulse
is then the negative of the original terminal vector. -/
theorem ImpulseBound.backward_decay (hl : ImpulseBound A k K r)
    (h : ∀ n, Area (A n)) (hk : TrivialKernel A) {x : ℤ → Plane} {B : ℝ}
    (hb : ∀ n, n ≤ k → ‖x n‖ ≤ B) (hx : ∀ n, n < k → x (n+1) = A n (x n)) :
    ∀ n : ℤ, n < k → ‖x n‖ ≤ K * (Real.exp (-r * |(k : ℝ) - n|) * ‖x k‖) := by
  let z : ℤ → Plane := fun n => if n < k then x n else 0
  let y : ℤ → Plane := fun n => if n = k then -x k else 0
  have hbound (n : ℤ) : ‖z n‖ ≤ B := by
    by_cases hn : n < k
    · simpa [z, hn] using hb n hn.le
    · simpa [z, hn] using (norm_nonneg _).trans (hb k le_rfl)
  have hz (n : ℤ) : z (n+1) = A n (z n) + y (n+1) := by
    rcases lt_trichotomy (n+1) k with hn | hn | hn
    · have hn' : n < k := by omega
      simp [z, y, hn.ne, hn, hn', hx n hn']
    · have hn' : n < k := by omega
      simp [z, y, hn, hn', ← hx n hn']
    · simp [z, y, hn.ne', not_lt.mpr hn.le, show ¬ n < k by omega, (h n).zero]
  intro n hn
  simpa [y, z, hn] using hl.estimate h hk (y := y) (fun _ hnk => ite_eq_right hnk)
    ⟨_, hbound⟩ hz n

/-- The inverse bound controls the angle without a compactness argument.
All vector norms here are the maximum norm. -/
theorem ImpulseBound.angle (hl : ImpulseBound A k K r) (h : ∀ n, Area (A n))
    (hi : Surjective A) (hs : Forward A k s) (hu : Backward A k u) :
    ‖s‖ * ‖u‖ ≤ K * |wedge s u| := by
  by_cases hs₀ : s = 0
  · simp [hs₀]
  have proj (v : Plane) : |wedge v u| * ‖s‖ ≤ K * ‖v‖ * |wedge s u| := by
    let y : ℤ → Plane := fun n => if n = k then v else 0
    have hy (n : ℤ) (hn : n ≠ k) : y n = 0 := ite_eq_right hn
    obtain ⟨z, hb, hz, hbound⟩ := hl y hy
    obtain ⟨hsz, huz⟩ := impulse_traces hy hb hz
    have he := hi.backward_isotropic h huz hu
    rw [wedge_sub_left, sub_eq_zero, show y k = v by simp [y]] at he
    obtain ⟨a, ha⟩ := wedge_eq_zero hs₀ (hi.forward_isotropic h hs hsz)
    have hineq : ‖z k‖ ≤ K * ‖v‖ := by simpa [y] using hbound k
    rw [ha, norm_smul, Real.norm_eq_abs] at hineq
    rw [← he, ha, wedge_smul_left, abs_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hineq (abs_nonneg _)
  rw [mul_comm, Prod.norm_def u, max_mul_of_nonneg _ _ (norm_nonneg s)]
  apply max_le
  · simpa [e₂, wedge, Prod.norm_def, Real.norm_eq_abs] using proj e₂
  · simpa [e₁, wedge, Prod.norm_def, Real.norm_eq_abs] using proj e₁

/-! ## Identification of the periodic traces -/

theorem Forward.sub (hs : Forward A k s) (hu : Forward A k u) (h : ∀ n, Area (A n)) :
    Forward A k (s - u) := by
  obtain ⟨x, rfl, ⟨B, hx⟩, ex⟩ := hs
  obtain ⟨y, rfl, ⟨C, hy⟩, ey⟩ := hu
  refine ⟨fun n => x n - y n, rfl,
    ⟨B + C, fun n => (norm_sub_le _ _).trans (add_le_add (hx n) (hy n))⟩, ?_⟩
  intro n hn
  simp only [ex n hn, ey n hn, (h n).sub]

theorem Backward.sub (hs : Backward A k s) (hu : Backward A k u) (h : ∀ n, Area (A n)) :
    Backward A k (s - u) := by
  obtain ⟨x, rfl, ⟨B, hx⟩, ex⟩ := hs
  obtain ⟨y, rfl, ⟨C, hy⟩, ey⟩ := hu
  refine ⟨fun n => x n - y n, rfl,
    ⟨B + C, fun n => (norm_sub_le _ _).trans (add_le_add (hx n) (hy n))⟩, ?_⟩
  intro n hn
  simp only [ex n hn, ey n hn, (h n).sub]

/-- When two bounded rays form a basis and the full kernel vanishes, they
exhaust the bounded variations on each side. -/
theorem lines_of_basis (h : ∀ n, Area (A n)) (hk : TrivialKernel A)
    (hs : Forward A k s) (hu : Backward A k u) (hw : wedge s u = 1) :
    (∀ v : Plane, Forward A k v ↔ ∃ c : ℝ, v = c • s) ∧
    (∀ v : Plane, Backward A k v ↔ ∃ c : ℝ, v = c • u) := by
  have decomp (v : Plane) : v = wedge v u • s + wedge s v • u := by
    simpa only [hw, one_smul] using wedge_decomp s u v
  constructor
  · intro v
    constructor
    · intro hv
      have hy : Backward A k (v - wedge v u • s) := by
        rw [sub_eq_iff_eq_add'.mpr (decomp v)]
        exact hu.smul h _
      exact ⟨_, sub_eq_zero.mp (hk.inter (hv.sub (hs.smul h _) h) hy)⟩
    · rintro ⟨c, rfl⟩
      exact hs.smul h c
  · intro v
    constructor
    · intro hv
      have hx : Forward A k (v - wedge s v • u) := by
        rw [sub_eq_iff_eq_add.mpr (decomp v)]
        exact hs.smul h _
      exact ⟨_, sub_eq_zero.mp (hk.inter hx (hv.sub (hu.smul h _) h))⟩
    · rintro ⟨c, rfl⟩
      exact hu.smul h c

/-- A real eigenvector of the period map lifts to a full variation, with
exact sampled values at all integer periods and a uniform within-period bound. -/
theorem periodic_eigenvector (h : ∀ n, Area (A n)) {p : ℕ} (hp : 0 < p)
    (hper : Function.Periodic A (p : ℤ)) {a : ℝ} (ha : a ≠ 0) {v : Plane}
    (hv : advance A p v = a • v) :
    ∃ (x : ℤ → Plane) (C : ℝ), 0 ≤ C ∧ x 0 = v ∧
      (∀ n, x (n+1) = A n (x n)) ∧ (∀ q : ℤ, x (q * p) = a ^ q • v) ∧
      ∀ n : ℤ, ‖x n‖ ≤ |a| ^ (n / p) * (‖v‖ * C) := by
  let z : ℤ → Plane := fun q => a ^ q • v
  have hz (q : ℤ) : z (q+1) = advance A p (z q) := by
    dsimp only [z]
    rw [zpow_add₀ ha, zpow_one, (area_advance h p).smul, hv, smul_smul]
  obtain ⟨C, hC, hb⟩ := fill_bound h hp
  refine ⟨fill A p z, C, hC, ?_, fill_step hp hper hz, ?_, ?_⟩
  · simp [fill, advance, z]
  · intro q
    simpa [advance, z] using fill_sample (A := A) (z := z) 0 hp q
  · intro n
    simpa only [z, norm_smul, Real.norm_eq_abs, abs_zpow, mul_assoc] using hb z n

/-- The monodromy eigenlines are exactly the two bounded trace spaces of
the full elementary itinerary, including all steps of a long word. -/
theorem periodic_lines (h : ∀ n, Area (A n)) (hk : TrivialKernel A) {p : ℕ}
    (hp : 0 < p) (hper : Function.Periodic A (p : ℤ)) :
    ∃ (s u : Plane) (a b : ℝ), wedge s u = 1 ∧ a * b = 1 ∧
      |a| < 1 ∧ 1 < |b| ∧ advance A p s = a • s ∧ advance A p u = b • u ∧
      (∀ v : Plane, Forward A 0 v ↔ ∃ c : ℝ, v = c • s) ∧
      (∀ v : Plane, Backward A 0 v ↔ ∃ c : ℝ, v = c • u) := by
  obtain ⟨s, u, a, b, hw, he, ha, hb, es, eu⟩ := periodic_saddle h hk hp hper
  have ha₀ : a ≠ 0 := left_ne_zero_of_mul (he ▸ one_ne_zero)
  have hb₀ : b ≠ 0 := right_ne_zero_of_mul (he ▸ one_ne_zero)
  refine ⟨s, u, a, b, hw, he, ha, hb, es, eu, lines_of_basis h hk ?_ ?_ hw⟩
  · obtain ⟨x, C, hC, hx, hz, _, hx'⟩ := periodic_eigenvector h hp hper ha₀ es
    rw [← hx]
    apply Forward.of_half (B := ‖s‖ * C) _ (fun n _ => hz n)
    intro n hn
    have hi : 0 ≤ n / p := Int.ediv_nonneg hn (Int.natCast_nonneg _)
    exact (hx' n).trans (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) hC)
      (zpow_le_one₀ (abs_pos.mpr ha₀) ha.le hi))
  · obtain ⟨x, C, hC, hx, hz, _, hx'⟩ := periodic_eigenvector h hp hper hb₀ eu
    rw [← hx]
    apply Backward.of_half (B := ‖u‖ * C) _ (fun n _ => hz n)
    intro n hn
    have hi : n / p ≤ 0 := by
      have hp' : (0 : ℤ) < p := by exact_mod_cast hp
      simpa only [Int.zero_ediv] using Int.ediv_le_ediv hp' hn
    exact (hx' n).trans (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) hC)
      (zpow_le_one_of_nonpos₀ hb.le hi))

end Kirchhoff.Hyperbolic
