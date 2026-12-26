module

public import Kirchhoff.Gevrey.Causal

@[expose] public section

/-!
# Selection from full-angle comparison

Use the two actual accumulated angles at every intermediate mark. The
individual halves may change substantially between continuations. Only
their sum needs to be stable. Consecutive half factors combine exactly in
the nominal complex structure, so the incoming vector is controlled by the
earlier full angles. No bound on the sensitivity of a complex argument is
needed.

All constants in the selection theorem are chosen from the nominal band
model and the band width before specifying the clock, the family of clipped
solutions or their cutoffs.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Causal

open Cascade Cascade.BandLimit Cascade.Directions
open Cascade.Products (segment segment_succ)
open Finset
open scoped Classical

abbrev Phases := Label → ℕ → ℝ

/-- A full elliptic angle has one contribution on each side of the mark. -/
def full (p : Phases) (i : Label) (m : ℕ) := p i (2*m) + p i (2*m-1)

/-- Signed, normalized half-stay model. The outgoing side has its fixed
matrix on the left, the incoming side on the right. -/
def half (M : Model) (p : Phases) (i : Label) (r : ℕ) : Op :=
  if M.H i (halfMark r) then rank (M.v i r) (M.w i r)
  else
    let R := Elliptic.turn (Elliptic.J (M.U i (halfMark r))) (p i r)
    if r % 2 = 0 then M.D i r * R else R * M.D i r

/-- Input just before applying the full rotation at the last intermediate
mark. Its only varying factors belong to strictly earlier marks. -/
def input (M : Model) (p : Phases) (m : ℕ) (t : TestId) : Plane :=
  M.D t.1 (2*m-1)
    (segment (half M p t.1) (t.2.1+1) (2*m-1-(t.2.1+1)) (M.v t.1 t.2.1))

def Pass (M : Model) (c : ℝ) (x : Run) (m : ℕ) (t : TestId) : Prop :=
  let v := input M x.phase m t
  let w := M.outgoing m t
  c * ‖w‖ * ‖v‖ ≤ |w (Elliptic.turn (Elliptic.J (M.testU m t)) (full x.phase t.1 m) v)|

/-- The comparison is local to a gap. The error is uniform over pairs of
cutoffs, including pairs with nonunique solutions at a fixed count. -/
def Comparison (M : Model) (K : ℕ) (base : ℕ → ℕ) (runs : Set Run) (ε : ℝ) : Prop :=
  ∀ m t, ∀ x ∈ runs, ∀ y ∈ runs, Pair K M.H base m t x y →
    |full y.phase t.1 m - (full x.phase t.1 m +
      2 * ((y.count m - x.count m : ℕ) : ℝ) * Elliptic.angle (M.testU m t))| ≤ ε ∧
    ∀ j, Inside t.2.1 t.2.2 j → j < m → |full y.phase t.1 j - full x.phase t.1 j| ≤ ε

/-- Bounds on a finite list of nominal types. -/
structure Constants (M : Model) (K : ℕ) where
  d : ℝ
  B : ℝ
  a : ℝ
  η : ℝ
  nominal : M.Bounds K d
  one : 1 ≤ B
  amp_pos : 0 < a
  sep_pos : 0 < η
  fixed : ∀ i r, r / 2 ∈ bands K i → ¬ M.H i (halfMark r) → ‖M.D i r‖ ≤ B
  ell : ∀ i r, r / 2 ∈ bands K i → ¬ M.H i (halfMark r) →
    Elliptic.Hyp (M.U i (halfMark r)) ∧ 1 + ‖Elliptic.J (M.U i (halfMark r))‖ ≤ B
  amp : ∀ m, ∀ t ∈ waitingTests K M.H m, ∀ (w : Row) (v : Plane),
    a * ‖w‖ * ‖v‖ ≤ ‖Elliptic.amp (Elliptic.J (M.testU m t)) w v‖
  sep : ∀ m, ∀ t ∈ waitingTests K M.H m, ∀ n : ℕ, 1 ≤ n → n ≤ budget K →
    2 * η ≤ |Real.sin (2 * n * Elliptic.angle (M.testU m t))|

variable {M : Model} {K m r s : ℕ} {i : Label} {ε : ℝ}

theorem constants (h : M.FiniteTypes K) : Nonempty (Constants M K) := by
  obtain ⟨d, hd⟩ := h.bounds
  obtain ⟨S, hS, hn, hs⟩ := h.elliptic
  obtain ⟨T, _, ht⟩ := h.fixed
  have hmem : ∀ m, ∀ t ∈ waitingTests K M.H m, M.testU m t ∈ S := by
    intro m t htest
    have hg := mem_waitingTests.mp htest
    have hm : (2*m)/2 ∈ bands K t.1 := by simpa using hg.both_halves.2.2
    have he : halfMark (2*m) = m := by unfold halfMark; omega
    simpa only [he, Model.testU] using hs t.1 (2*m) hm (by rw [he]; exact hg.mark_elliptic)
  have hirr : ∀ θ ∈ S.image Elliptic.angle, Waiting.Nonresonant (budget K) θ := by
    intro θ hθ
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hθ
    exact Waiting.nonresonant_of_irrational ((hS A hA).irrational (hn A hA)) _
  obtain ⟨η, hη, hsep⟩ := Waiting.separation hirr
  obtain ⟨a, ha, ha'⟩ := Elliptic.uniform_amp finrank_euclideanSpace_fin S hS
  let B := 1 + (∑ U ∈ S, ‖Elliptic.J U‖) + ∑ D ∈ T, ‖D‖
  have h₁ : 0 ≤ ∑ U ∈ S, ‖Elliptic.J U‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h₂ : 0 ≤ ∑ D ∈ T, ‖D‖ := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨d, B, a, η, hd, by unfold B; linarith, ha, hη, ?_, ?_, ?_, ?_⟩
  · intro i r hr hh
    have he := single_le_sum (f := fun D : Op => ‖D‖) (fun _ _ => norm_nonneg _) (ht i r hr hh)
    unfold B
    linarith
  · intro i r hr hh
    have he := single_le_sum (f := fun U : Op => ‖Elliptic.J U‖)
      (fun _ _ => norm_nonneg _) (hs i r hr hh)
    exact ⟨hS _ (hs i r hr hh), by unfold B; linarith⟩
  · exact fun m t htest => ha' _ (hmem m t htest)
  · exact fun m t htest => hsep _ (mem_image_of_mem _ (hmem m t htest))

theorem half_out (p : Phases) (he : ¬ M.H i m) :
    half M p i (2*m) = M.D i (2*m) * Elliptic.turn (Elliptic.J (M.U i m)) (p i (2*m)) := by
  simp [half, show halfMark (2*m) = m by unfold halfMark; omega, he]

theorem half_in (p : Phases) (he : ¬ M.H i m) (hm : 0 < m) :
    half M p i (2*m-1) = Elliptic.turn (Elliptic.J (M.U i m)) (p i (2*m-1)) * M.D i (2*m-1) := by
  simp [half, show halfMark (2*m-1) = m by unfold halfMark; omega, he,
    show (2*m-1) % 2 ≠ 0 by omega]

namespace Constants

variable (c : Constants M K)

theorem pos : 0 < c.B := zero_lt_one.trans_le c.one

/-- A common lower bound on every elliptic half, without controlling the angle. -/
def lower := c.d * c.B⁻¹

theorem lower_pos : 0 < c.lower := mul_pos c.nominal.pos (inv_pos.mpr c.pos)

theorem lower_le : c.lower ≤ c.d :=
  mul_le_of_le_one_right c.nominal.pos.le (inv_le_one_of_one_le₀ c.one)

theorem lower_one : c.lower ≤ 1 := c.lower_le.trans c.nominal.one

theorem ell_at (hm : m ∈ bands K i) (he : ¬M.H i m) :
    Elliptic.Hyp (M.U i m) ∧ 1 + ‖Elliptic.J (M.U i m)‖ ≤ c.B := by
  have h := c.ell i (2*m) (by simpa using hm)
    (by rw [show halfMark (2*m) = m by unfold halfMark; omega]; exact he)
  rwa [show halfMark (2*m) = m by unfold halfMark; omega] at h

theorem half_lower (p : Phases) (hr : r/2 ∈ bands K i) (he : ¬ M.H i (halfMark r)) :
    Lower c.lower (half M p i r) := by
  obtain ⟨hh,hb⟩ := c.ell i r hr he
  have hinv : Lower c.B⁻¹
      (Elliptic.turn (Elliptic.J (M.U i (halfMark r))) (p i r)) := by
    have hsq := hh.J_sq finrank_euclideanSpace_fin
    refine ⟨Elliptic.turn (Elliptic.J (M.U i (halfMark r))) (-(p i r)), ?_, ?_, ?_⟩
    · rw [← Elliptic.turn_add hsq, add_neg_cancel, Elliptic.turn_zero]
    · rw [← Elliptic.turn_add hsq, neg_add_cancel, Elliptic.turn_zero]
    · exact (mul_le_mul_of_nonneg_left ((Elliptic.norm_turn_le ..).trans hb)
        (inv_pos.mpr c.pos).le).trans_eq (inv_mul_cancel₀ c.pos.ne')
  have hd := c.nominal.fixed i r hr he
  simp only [half, ite_eq_right he, lower]
  split
  · exact hd.mul hinv c.nominal.pos.le (inv_pos.mpr c.pos).le
  · rw [mul_comm c.d]
    exact hinv.mul hd (inv_pos.mpr c.pos).le c.nominal.pos.le

include c in
/-- Group both halves of each intermediate mark before comparing products. -/
theorem both (p : Phases) (hm : m ∈ bands K i) (he : ¬M.H i m) (hm' : 0 < m) :
    half M p i (2*m) * half M p i (2*m-1) =
      M.D i (2*m) * Elliptic.turn (Elliptic.J (M.U i m)) (full p i m) * M.D i (2*m-1) := by
  rw [half_out p he, half_in p he hm', full,
    Elliptic.turn_add ((c.ell_at hm he).1.J_sq finrank_euclideanSpace_fin)]
  simp only [mul_assoc]

def block (M : Model) (p : Phases) (i : Label) (m : ℕ) : Op :=
  half M p i (2*m) * half M p i (2*m-1)

theorem block_lower (p : Phases) (hm : m ∈ bands K i) (hm₀ : m-1 ∈ bands K i)
    (he : ¬M.H i m) (hm' : 0 < m) : Lower (c.lower^2) (block M p i m) := by
  have h₁ : (2*m-1)/2 ∈ bands K i := by rwa [show (2*m-1)/2 = m-1 by omega]
  have h₂ : (2*m)/2 ∈ bands K i := by simpa using hm
  have he₁ : ¬M.H i (halfMark (2*m-1)) := by rwa [show halfMark (2*m-1) = m by unfold halfMark; omega]
  have he₂ : ¬M.H i (halfMark (2*m)) := by rwa [show halfMark (2*m) = m by unfold halfMark; omega]
  rw [sq]
  exact (c.half_lower p h₂ he₂).mul (c.half_lower p h₁ he₁) c.lower_pos.le c.lower_pos.le

theorem block_bounds (p q : Phases) (hm : m ∈ bands K i) (hm₀ : m-1 ∈ bands K i)
    (he : ¬M.H i m) (hm' : 0 < m) (hph : |full q i m - full p i m| ≤ ε) :
    ‖block M q i m‖ ≤ c.B^3 ∧
    ‖block M q i m - block M p i m‖ ≤ c.B^3 * ε := by
  have h₁ : (2*m-1)/2 ∈ bands K i := by rwa [show (2*m-1)/2 = m-1 by omega]
  have h₂ : (2*m)/2 ∈ bands K i := by simpa using hm
  have he₁ : ¬M.H i (halfMark (2*m-1)) := by rwa [show halfMark (2*m-1) = m by unfold halfMark; omega]
  have he₂ : ¬M.H i (halfMark (2*m)) := by rwa [show halfMark (2*m) = m by unfold halfMark; omega]
  have hB := c.pos
  have hJ := (c.ell_at hm he).2
  have sandwich (A : Op) :
      ‖M.D i (2*m) * A * M.D i (2*m-1)‖ ≤ c.B * ‖A‖ * c.B :=
    (norm_mul_le ..).trans (mul_le_mul
      ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (c.fixed _ _ h₂ he₂)
        (norm_nonneg _))) (c.fixed _ _ h₁ he₁) (norm_nonneg _) (by positivity))
  rw [block, block, c.both q hm he hm', c.both p hm he hm']
  constructor
  · apply (sandwich _).trans
    rw [pow_succ, sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((Elliptic.norm_turn_le ..).trans hJ) hB.le) hB.le
  · rw [← sub_mul, ← mul_sub]
    apply (sandwich _).trans
    have h := (turn_lipschitz (Elliptic.J (M.U i m)) (full q i m) (full p i m)).trans
      (mul_le_mul hJ hph (abs_nonneg _) hB.le)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hB.le) hB.le).trans_eq
      (by ring)

/-- The relative error of the vector under one further bounded invertible block. -/
def step := max 1 (2 * c.B^3 / c.lower^2)

theorem step_one : 1 ≤ c.step := le_max_left ..

theorem advance {A A' : Op} {v v' : Plane}
    (hε : 0 ≤ ε) (n : ℕ) (hA : Lower (c.lower^2) A)
    (hA' : ‖A'‖ ≤ c.B^3) (hΔ : ‖A' - A‖ ≤ c.B^3 * ε)
    (hvec : ‖v' - v‖ ≤ ε * c.step^n * ‖v‖) :
    ‖A' v' - A v‖ ≤ ε * c.step^(n+1) * ‖A v‖ := by
  have hB := c.pos
  have hq := c.lower_pos
  have hL := zero_lt_one.trans_le c.step_one
  have hm : 2 * c.B^3 * ‖v‖ ≤ c.step * ‖A v‖ := by
    have hsmall := (div_le_iff₀ (sq_pos_of_pos hq)).mp
      (show 2 * c.B^3 / c.lower^2 ≤ c.step from le_max_right ..)
    refine (mul_le_mul_of_nonneg_right hsmall (norm_nonneg v)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA.apply (sq_nonneg _) _) hL.le
  have hsplit : A' v' - A v = A' (v' - v) + (A' - A) v := by
    rw [map_sub, show (A' - A) v = A' v - A v from rfl]
    abel
  rw [hsplit]
  refine (norm_add_le ..).trans ?_
  calc
    _ ≤ c.B^3 * (ε * c.step^n * ‖v‖) + (c.B^3 * ε) * ‖v‖ := by
      exact add_le_add ((A'.le_opNorm _).trans (mul_le_mul hA' hvec (norm_nonneg _) (by positivity)))
        (((A' - A).le_opNorm _).trans (mul_le_mul_of_nonneg_right hΔ (norm_nonneg v)))
    _ ≤ (ε * c.step^n) * (2 * c.B^3 * ‖v‖) := by
      linarith only [mul_le_mul_of_nonneg_left
        (one_le_pow₀ (n := n) c.step_one) (show 0 ≤ c.B^3 * ε * ‖v‖ by positivity)]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hm (show 0 ≤ ε * c.step^n by positivity)).trans_eq
      (by rw [pow_succ]; ring)

theorem earlier (g : WaitingTest (bands K) M.H m i r s)
    (p q : Phases) (hε : 0 ≤ ε)
    (hph : ∀ j, Inside r s j → j < m → |full q i j - full p i j| ≤ ε)
    (n : ℕ) (hn : r+1+2*n ≤ 2*m-1) :
    let v := M.v i r
    ‖segment (half M q i) (r+1) (2*n) v - segment (half M p i) (r+1) (2*n) v‖ ≤
      ε * c.step^n * ‖segment (half M p i) (r+1) (2*n) v‖ := by
  have hinside := g.inside
  unfold Inside at hinside
  have hr := (g.toGap.parity (by omega)).1
  dsimp only
  induction n with
  | zero => simpa using (mul_nonneg hε (norm_nonneg (M.v i r)))
  | succ n ih =>
    let j := r/2 + 1 + n
    have hj : Inside r s j := by unfold j Inside; omega
    have hjm : j < m := by unfold j; omega
    have h1 : r + 1 + 2*n = 2*j - 1 := by unfold j; omega
    have h2 : r + 1 + (2*n+1) = 2*j := by unfold j; omega
    obtain ⟨hj',hl,hu⟩ := hj
    have he : ¬M.H i j := by
      rw [← show halfMark (2*j) = j by unfold halfMark; omega]
      exact g.between _ (by omega) hu
    have hm₀ := g.covered (2*j-1) hl.le (by omega)
    rw [show (2*j-1)/2 = j-1 by omega] at hm₀
    have hm := g.covered (2*j) (by omega) hu.le
    rw [show (2*j)/2 = j by omega] at hm
    have hlow := c.block_lower p hm hm₀ he hj'
    obtain ⟨hupper,hdiff⟩ := c.block_bounds p q hm hm₀ he hj' (hph j ⟨hj',hl,hu⟩ hjm)
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    simp only [segment_succ, h1, h2, ← mul_assoc]
    have h := c.advance hε n hlow hupper hdiff (ih (by omega))
    exact h

/-- The influence of earlier turns is uniform over lengths and labels. -/
theorem input_diff (g : WaitingTest (bands K) M.H m i r s)
    (p q : Phases) (hε : 0 ≤ ε)
    (hph : ∀ j, Inside r s j → j < m → |full q i j - full p i j| ≤ ε) :
    ‖input M q m (i,r,s) - input M p m (i,r,s)‖ ≤
      ε * c.step^(Model.width K) * ‖input M p m (i,r,s)‖ := by
  have hi := g.inside
  unfold Inside at hi
  have hr := (g.toGap.parity (by omega)).1
  let n := m - (r/2+1)
  have hn : 2*m-1-(r+1) = 2*n := by unfold n; omega
  have hsize : n + 1 ≤ Model.width K := by
    have h₀ := ((mem_bands_iff ..).mp (g.covered _ le_rfl g.lt.le)).1
    have h₁ := ((mem_bands_iff ..).mp g.both_halves.2.2).1
    unfold WithinBand at h₀ h₁
    unfold n Model.width
    omega
  have hm := g.covered (2*m-1) (by omega) (by omega)
  have he := g.between (2*m-1) (by omega) (by omega)
  have hd : Lower (c.lower^2) (M.D i (2*m-1)) :=
    (c.nominal.fixed i _ hm he).mono ((sq_le c.lower_pos.le c.lower_one).trans c.lower_le)
  have hu := (c.fixed i _ hm he).trans (le_self_pow₀ c.one (by decide : (3 : ℕ) ≠ 0))
  have hΔ : ‖M.D i (2*m-1) - M.D i (2*m-1)‖ ≤ c.B^3 * ε := by
    have := c.pos
    simp only [sub_self, norm_zero]
    positivity
  have hh := c.advance hε n hd hu hΔ (c.earlier g p q hε hph n (by omega))
  dsimp only [input]
  rw [hn]
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ c.step_one hsize) hε) (norm_nonneg _))

/-- Margin independent of the clock and of every trial table. -/
def margin := c.η * c.a / 4

theorem margin_pos : 0 < c.margin := by
  have := c.amp_pos
  have := c.sep_pos
  unfold margin
  positivity

def tolerance := min 1 (c.margin / (2 * c.B)) / c.step^(Model.width K)

theorem tolerance_pos : 0 < c.tolerance := by
  have := c.margin_pos
  have := c.pos
  have := zero_lt_one.trans_le c.step_one
  unfold tolerance
  positivity

theorem incompatible {base : ℕ → ℕ} {runs : Set Run}
    (h : Comparison M K base runs c.tolerance)
    (m : ℕ) (t : TestId) (x : Run) (hx : x ∈ runs) (y : Run) (hy : y ∈ runs)
    (p : Pair K M.H base m t x y) :
    ¬Pass M c.margin x m t → ¬Pass M c.margin y m t → False := by
  intro bad bad'
  have g := p.test
  have ht : t ∈ waitingTests K M.H m := mem_waitingTests.mpr g
  have hsep := c.sep m t ht _ p.range.1 p.range.2
  have hamp := c.amp m t ht (M.outgoing m t) (input M x.phase m t)
  have hB := (c.ell_at g.both_halves.2.2 g.mark_elliptic).2
  obtain ⟨hφ,hpast⟩ := h m t x hx y hy p
  have hin := c.input_diff g x.phase y.phase c.tolerance_pos.le hpast
  let ε := min 1 (c.margin / (2 * c.B))
  have hpos : 0 < c.step^(Model.width K) := one_pos.trans_le (one_le_pow₀ c.step_one)
  have hcancel : c.tolerance * c.step^(Model.width K) = ε := div_mul_cancel₀ _ hpos.ne'
  have hε : c.tolerance ≤ ε :=
    (le_mul_of_one_le_right c.tolerance_pos.le (one_le_pow₀ c.step_one)).trans_eq hcancel
  have hsmall : 3 * c.margin + 2 * c.B * ε ≤ 2 * c.η * c.a := by
    have he := (le_div_iff₀ (mul_pos (by norm_num) c.pos)).mp
      (show ε ≤ c.margin / (2 * c.B) from min_le_right ..)
    have hc := c.margin_pos
    unfold margin at *
    linarith only [he, hc]
  rw [hcancel] at hin
  exact no_two_small hB c.sep_pos (min_le_left ..) c.margin_pos hsmall hamp hsep
    (hφ.trans hε) hin (lt_of_not_ge bad) (lt_of_not_ge bad')

/-- A single infinite list protects every test in every clipped fixed
point of every retained finite problem, even under later changes of
the counts after the last intervening elliptic mark. -/
theorem choose {base : ℕ → ℕ} {runs : Set Run}
    (h : Comparison M K base runs c.tolerance) :
    ∃ n : ℕ → ℕ, Window K base n ∧
      ∀ m, ∀ x ∈ runs, Window K base x.count → (∀ j ≤ m, x.count j = n j) →
        ∀ t ∈ finiteTests K x.cutoff M.H m, Pass M c.margin x m t :=
  choose_prefix K M.H base runs (Pass M c.margin) (c.incompatible h)

end Constants

/-- Quantifier order for direct use in a new clock construction. -/
theorem select (h : M.FiniteTypes K) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ (base : ℕ → ℕ) (runs : Set Run),
      Comparison M K base runs ε →
      ∃ n : ℕ → ℕ, Window K base n ∧
        ∀ x ∈ runs, x.count = n → ∀ m, ∀ t ∈ finiteTests K x.cutoff M.H m,
          Pass M c x m t := by
  obtain ⟨c⟩ := constants h
  refine ⟨c.tolerance, c.margin, c.tolerance_pos, c.margin_pos, ?_⟩
  intro base runs hcomp
  obtain ⟨n,hw,hp⟩ := c.choose hcomp
  exact ⟨n,hw, fun x hx he m => hp m x hx (he.symm ▸ hw)
    (fun j _ => congrFun he j)⟩

end Kirchhoff.Gevrey.Causal
