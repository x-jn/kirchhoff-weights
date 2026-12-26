module

public import Kirchhoff.Dynamics.Hyperbolic

@[expose] public section

/-!
# Nonsingular coordinates for a passive pair

The reference pair is followed in physical time, including any changes of
orientation at returns. The second coordinate is the negative Wronskian,
without division by the detuning.
-/

noncomputable section

namespace Kirchhoff.Weights.WordTransfer

open Hyperbolic Filter
open scoped Topology

abbrev End := Plane → Plane

def radius (q : Plane) : ℝ := q.1 ^ 2 + q.2 ^ 2

def normal (q : Plane) : Plane := (q.2 / radius q, -q.1 / radius q)

def read (q w : Plane) : Plane :=
  ((q.1 * w.1 + q.2 * w.2) / radius q, -wedge q w)

def write (q u : Plane) : Plane := u.1 • q + u.2 • normal q

theorem radius_ne {q : Plane} (hq : q ≠ 0) : radius q ≠ 0 := by
  intro h
  apply hq
  unfold radius at h
  exact Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg q.2]))
    (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg q.1]))

theorem write_read {q : Plane} (hq : q ≠ 0) (w : Plane) : write q (read q w) = w := by
  have h := radius_ne hq
  ext <;> simp [write, read, normal, wedge] <;> field_simp <;> unfold radius <;> ring

theorem read_write {q : Plane} (hq : q ≠ 0) (u : Plane) : read q (write q u) = u := by
  have h := radius_ne hq
  ext <;> simp [write, read, normal, wedge] <;> field_simp <;> unfold radius <;> ring

theorem write_first (q : Plane) : write q e₁ = q := by simp [write, e₁]

theorem write_second (q : Plane) : write q e₂ = normal q := by simp [write, e₂]

theorem read_ne {q w : Plane} (hq : q ≠ 0) (hw : w ≠ 0) : read q w ≠ 0 := by
  intro he
  apply hw
  rw [← write_read hq w, he]
  simp [write]

theorem read_neg (q w : Plane) : read (-q) w = -read q w := by
  ext <;> simp [read, wedge, radius] <;> ring

theorem write_neg (q u : Plane) : write (-q) u = -write q u := by
  ext <;> simp [write, normal, radius] <;> ring

theorem read_opp (q w : Plane) : read q (-w) = -read q w := by
  ext <;> simp [read, wedge] <;> ring

theorem read_wedge {q : Plane} (hq : q ≠ 0) (w v : Plane) :
    wedge (read q w) (read q v) = -wedge w v := by
  have h := radius_ne hq
  simp only [read, wedge]
  field_simp
  unfold radius
  ring

theorem write_wedge {q : Plane} (hq : q ≠ 0) (u v : Plane) :
    wedge (write q u) (write q v) = -wedge u v := by
  rw [← neg_neg (wedge (write q u) _), ← read_wedge hq, read_write hq, read_write hq]

def moving (q r : Plane) (T : End) (u : Plane) : Plane := read r (T (write q u))

theorem moving_area {q r : Plane} {T : End} (hq : q ≠ 0) (hr : r ≠ 0) (hT : Area T) :
    Area (moving q r T) := by
  intro x y
  rw [moving, moving, read_wedge hr, hT, write_wedge hq, neg_neg]

theorem moving_mul {q r s : Plane} (hr : r ≠ 0) (T U : End) :
    moving r s U ∘ moving q r T = moving q s (U ∘ T) := by
  funext v
  simp only [Function.comp_apply, moving, write_read hr]

theorem moving_sign {e : ℝ} (he : e ^ 2 = 1) {T : End} (hT : Area T) (q r : Plane) :
    moving (e • q) (e • r) T = moving q r T := by
  rcases sq_eq_one_iff.mp he with h | h
  · rw [h, one_smul, one_smul]
  · funext u
    rw [h, neg_one_smul, neg_one_smul, moving, write_neg, read_neg,
      ← neg_one_smul ℝ (write q u), hT.smul, neg_one_smul, read_opp, neg_neg]
    rfl

theorem moving_trace {q : Plane} (hq : q ≠ 0) {T : End} (hT : Area T) :
    tr (moving q q T) = tr T := by
  have h := radius_ne hq
  rw [tr, moving, moving, write_first, write_second, hT.expansion q, hT.expansion (normal q)]
  simp [read, wedge, normal, tr]
  field_simp
  unfold radius
  ring

theorem area_mul {A B : End} (ha : Area A) (hb : Area B) : Area (A ∘ B) := by
  intro x y
  exact (ha _ _).trans (hb _ _)

theorem trace_square {A : End} (ha : Area A) : tr (A ∘ A) = tr A ^ 2 - 2 := by
  simp only [tr, Function.comp_apply, ha.cayley, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  simp only [e₁, e₂]
  ring

/-- A positive matrix expressed by its columns in a moving basis. -/
structure Positive (M : End) : Prop where
  area : Area M
  a : 0 < (M e₁).1
  b : 0 < (M e₂).1
  c : 0 < (M e₁).2
  d : 0 < (M e₂).2

theorem Positive.comp {A B : End} (hA : Positive A) (hB : Positive B) : Positive (A ∘ B) := by
  refine ⟨area_mul hA.area hB.area, ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, hA.area.expansion]
    exact add_pos (mul_pos hB.a hA.a) (mul_pos hB.c hA.b)
  · rw [Function.comp_apply, hA.area.expansion]
    exact add_pos (mul_pos hB.b hA.a) (mul_pos hB.d hA.b)
  · rw [Function.comp_apply, hA.area.expansion]
    exact add_pos (mul_pos hB.a hA.c) (mul_pos hB.c hA.d)
  · rw [Function.comp_apply, hA.area.expansion]
    exact add_pos (mul_pos hB.b hA.c) (mul_pos hB.d hA.d)

theorem Positive.trace_gt {M : End} (h : Positive M) : 2 < tr M := by
  have hd := h.area e₁ e₂
  rw [wedge_basis, wedge] at hd
  unfold tr
  apply (sq_lt_sq₀ (by norm_num) (add_pos h.a h.d).le).mp
  nlinarith only [hd, mul_pos h.c h.b, sq_nonneg ((M e₁).1 - (M e₂).2)]

def Q (u : Plane) : ℝ := u.1 * u.2

private theorem quadratic_pos {a b c d x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : a*d - c*b = 1) (hn : (x,y) ≠ (0,0)) :
    x*y < (x*a+y*b)*(x*c+y*d) := by
  by_cases hy : y = 0
  · have hx : x ≠ 0 := fun h => hn (Prod.ext h hy)
    rw [hy]
    nlinarith only [mul_pos (sq_pos_of_ne_zero hx) (mul_pos ha hc)]
  · have hp := add_pos_of_nonneg_of_pos (mul_nonneg hc.le (sq_nonneg (x*a + y*b)))
      (mul_pos hb (sq_pos_of_ne_zero hy))
    have hu : a * ((x*a+y*b)*(x*c+y*d)-x*y) = c * (x*a + y*b)^2 + b*y^2 := by
      linear_combination (x*a+y*b)*y * he
    exact sub_pos.mp (pos_of_mul_pos_right (hu.symm ▸ hp) ha.le)

theorem Positive.increase {M : End} (h : Positive M) {u : Plane} (hu : u ≠ 0) :
    Q u < Q (M u) := by
  have hd := h.area e₁ e₂
  rw [wedge_basis, wedge] at hd
  rw [h.area.expansion u]
  exact quadratic_pos h.a h.b h.c hd hu

/-- The indefinite form remains small whenever the physical column is small,
even without uniform control on the changing reference frame. -/
theorem Q_read_abs_le (q w : Plane) : |Q (read q w)| ≤ radius w := by
  by_cases h : q = 0
  · subst q
    simp [Q, read, radius, wedge, add_nonneg (sq_nonneg w.1) (sq_nonneg w.2)]
  have hpos : 0 < radius q := lt_of_le_of_ne
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (radius_ne h).symm
  simp only [Q, read, div_mul_eq_mul_div, abs_div, abs_of_pos hpos]
  rw [div_le_iff₀ hpos, abs_le]
  unfold radius wedge
  have h₁ := sq_nonneg (q.1*w.1 + q.2*w.2 + (q.1*w.2 - q.2*w.1))
  have h₂ := sq_nonneg (q.1*w.1 + q.2*w.2 - (q.1*w.2 - q.2*w.1))
  constructor <;> nlinarith only [h₁, h₂]

theorem Q_read_tendsto {α : Type*} {l : Filter α} {w : α → Plane}
    (hw : Tendsto w l (𝓝 0)) (q : α → Plane) :
    Tendsto (fun n => Q (read (q n) (w n))) l (𝓝 0) := by
  have h : Tendsto (fun n => radius (w n)) l (𝓝 0) := by
    have hcont : Continuous radius := by unfold radius; fun_prop
    simpa [radius, Function.comp_def] using (hcont.tendsto 0).comp hw
  exact squeeze_zero_norm (fun n => Q_read_abs_le (q n) (w n)) h

/-- Opposite decays are impossible for the very same column. -/
theorem exclude_decay {q w : ℤ → Plane}
    (hp : ∀ k, Q (read (q k) (w k)) < Q (read (q (k+1)) (w (k+1))))
    (hl : Tendsto w atBot (𝓝 0)) (hr : Tendsto w atTop (𝓝 0)) : False := by
  let f := fun n => Q (read (q n) (w n))
  have hm : StrictMono f := strictMono_int_of_lt_succ hp
  have h₀ : 0 ≤ f 0 :=
    le_of_tendsto (Q_read_tendsto hl q) ((eventually_le_atBot (0:ℤ)).mono fun _ h => hm.monotone h)
  have h₁ : f 1 ≤ 0 :=
    ge_of_tendsto (Q_read_tendsto hr q) ((eventually_ge_atTop (1:ℤ)).mono fun _ h => hm.monotone h)
  exact (not_lt_of_ge (h₁.trans h₀)) (hm zero_lt_one)

end Kirchhoff.Weights.WordTransfer
