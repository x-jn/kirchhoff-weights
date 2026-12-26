module

public import Kirchhoff.PDE.Joint
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# Differentiating a rapidly decreasing modal solution

The estimates here use compact time intervals that include the initial time.
We keep all polynomial moments in the induction, so multiplication by a
frequency is allowed at each order. A mode sum may occur in a coefficient
of the equation. Differentiating that sum uses the uniform majorant at
the next order, including at the initial time.
-/

noncomputable section

namespace Kirchhoff

open Set Filter
open scoped Topology ContDiff

variable {T : ℝ} {f g : ℝ → ℕ → ℝ}

namespace RapidOn

private lemma freq_nonneg (n : ℕ) : 0 ≤ freq n :=
  add_nonneg (Nat.cast_nonneg _) zero_le_one

/-- A zeroth-order majorant in norm form. -/
theorem majorant (hf : RapidOn T f) {τ : ℝ} (hτ : τ ∈ Ico 0 T) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ t ∈ Icc 0 τ, ∀ n, ‖f t n‖ ≤ M n := by
  simpa only [pow_zero, one_mul, Real.norm_eq_abs] using hf τ hτ 0

theorem summable (hf : RapidOn T f) {t : ℝ} (ht : t ∈ Ico 0 T) : Summable (f t) := by
  obtain ⟨M, hm, hb⟩ := hf.majorant ht
  exact hm.of_norm_bounded (hb t ⟨ht.1, le_rfl⟩)

theorem congr (hf : RapidOn T f) (hfg : ∀ t ∈ Ico 0 T, ∀ n, f t n = g t n) :
    RapidOn T g := by
  intro τ hτ k
  obtain ⟨M, hm, hb⟩ := hf τ hτ k
  refine ⟨M, hm, fun t ht n => ?_⟩
  rw [← hfg t ⟨ht.1, ht.2.trans_lt hτ.2⟩ n]
  exact hb t ht n

theorem add (hf : RapidOn T f) (hg : RapidOn T g) :
    RapidOn T (fun t n => f t n + g t n) := by
  intro τ hτ k
  obtain ⟨A, ha, hfa⟩ := hf τ hτ k
  obtain ⟨B, hb, hgb⟩ := hg τ hτ k
  refine ⟨fun n => A n + B n, ha.add hb, fun t ht n => ?_⟩
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg (freq_nonneg n) k)).trans
  rw [mul_add]
  exact add_le_add (hfa t ht n) (hgb t ht n)

/-- The frequency cost in each differentiation is absorbed by the next moment. -/
theorem mul_freq (hf : RapidOn T f) : RapidOn T (fun t n => freq n * f t n) := by
  intro τ hτ k
  obtain ⟨M, hm, hb⟩ := hf τ hτ (k + 1)
  refine ⟨M, hm, fun t ht n => ?_⟩
  rw [abs_mul, abs_of_nonneg (freq_nonneg n), ← mul_assoc, ← pow_succ]
  exact hb t ht n

theorem bounded_mul (hg : RapidOn T g)
    (h : ∀ τ ∈ Ico 0 T, ∃ C : ℝ, ∀ t ∈ Icc 0 τ, ∀ n, |f t n| ≤ C) :
    RapidOn T (fun t n => f t n * g t n) := by
  intro τ hτ k
  obtain ⟨C, hc⟩ := h τ hτ
  obtain ⟨M, hm, hb⟩ := hg τ hτ k
  refine ⟨fun n => C * M n, hm.mul_left C, fun t ht n => ?_⟩
  rw [abs_mul, mul_left_comm]
  exact mul_le_mul (hc t ht n) (hb t ht n)
    (mul_nonneg (pow_nonneg (freq_nonneg n) k) (abs_nonneg _))
    ((abs_nonneg _).trans (hc t ht n))

theorem const_mul (hf : RapidOn T f) (b : ℝ) : RapidOn T (fun t n => b * f t n) :=
  hf.bounded_mul (f := fun _ _ => b) fun _ _ => ⟨|b|, fun _ _ _ => le_rfl⟩

theorem mul (hf : RapidOn T f) (hg : RapidOn T g) :
    RapidOn T (fun t n => f t n * g t n) := by
  apply hg.bounded_mul
  intro τ hτ
  obtain ⟨M, hm, hb⟩ := hf.majorant hτ
  refine ⟨∑' n, M n, fun t ht n => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hb t ht n).trans (hm.le_tsum n fun j _ => (norm_nonneg _).trans (hb t ht j))

theorem square (hf : RapidOn T f) : RapidOn T (fun t n => f t n ^ 2) := by
  simpa only [sq] using hf.mul hf

theorem tsum_mul (hf : RapidOn T f) (hg : RapidOn T g) :
    RapidOn T (fun t n => (∑' i, f t i) * g t n) := by
  apply hg.bounded_mul
  intro τ hτ
  obtain ⟨M, hm, hb⟩ := hf.majorant hτ
  refine ⟨∑' n, M n, fun t ht _ => ?_⟩
  have hs := (hf.summable (t := t) ⟨ht.1, ht.2.trans_lt hτ.2⟩).norm
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (hb t ht) hm)

theorem modalStrain_mul (hf : RapidOn T f) (hg : RapidOn T g) :
    RapidOn T (fun t n => modalStrain f t * g t n) :=
  hf.square.tsum_mul hg

/-- Uniform majorants for a series of modes and its derivative justify
termwise differentiation on the whole half-open time interval. -/
theorem hasDerivWithinAt_tsum (hf : RapidOn T f) (hg : RapidOn T g)
    (hd : ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => f s n) (g t n) (Ici 0) t)
    (t : ℝ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s => ∑' n, f s n) (∑' n, g t n) (Ici 0) t := by
  obtain ⟨τ, hlt, hτ⟩ := exists_between ht.2
  obtain ⟨M, hm, hb⟩ := hg.majorant (τ := τ) ⟨ht.1.trans hlt.le, hτ⟩
  have hsub : Icc (0 : ℝ) τ ⊆ Ico 0 T := fun _ hy => ⟨hy.1, hy.2.trans_lt hτ⟩
  have hmem : Icc (0 : ℝ) τ ∈ 𝓝[Ici 0] t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)]
      with y hy hyτ using ⟨hy, le_of_lt hyτ⟩
  exact (hasDerivWithinAt_tsum_of_convex
    (f := fun n s => f s n) (f' := fun n s => g s n) (convex_Icc 0 τ) hm
    (fun n y hy => (hd y (hsub hy) n).mono Icc_subset_Ici_self)
    (fun n y hy => hb y hy n) (fun y hy => hf.summable (hsub hy))
    (x := t) ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin hmem

/-- The derivative of the squared norm is a convergent series of products. -/
theorem hasDerivWithinAt_modalStrain (hf : RapidOn T f) (hg : RapidOn T g)
    (hd : ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => f s n) (g t n) (Ici 0) t)
    (t : ℝ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (modalStrain f) (∑' n, 2 * f t n * g t n) (Ici 0) t := by
  refine hf.square.hasDerivWithinAt_tsum ((hf.const_mul 2).mul hg) ?_ t ht
  intro s hs n
  have h := (hd s hs n).pow 2
  simp at h
  exact h

end RapidOn

namespace TimeJet

/-- A time derivative on the physical time interval. Its values at times
outside the interval need not agree with any particular extension. -/
def Derives (T : ℝ) (f g : ℝ → ℕ → ℝ) : Prop :=
  ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => f s n) (g t n) (Ici 0) t

/-- A finite tower of rapidly decreasing time derivatives. The witnesses
make the product rule available without an expansion into binomial sums. -/
def Jet (T : ℝ) : ℕ → (ℝ → ℕ → ℝ) → Prop
  | 0, f => RapidOn T f
  | k + 1, f => RapidOn T f ∧ ∃ g, Derives T f g ∧ Jet T k g

variable {k : ℕ}

theorem Jet.rapid (hf : Jet T k f) : RapidOn T f := by
  cases k with
  | zero => exact hf
  | succ _ => exact hf.1

theorem Jet.lower (hf : Jet T (k + 1) f) : Jet T k f := by
  induction k generalizing f with
  | zero => exact hf.1
  | succ _ ih =>
    obtain ⟨h, f', hd, h'⟩ := hf
    exact ⟨h, f', hd, ih h'⟩

theorem Jet.congr (hf : Jet T k f)
    (he : ∀ t ∈ Ico 0 T, ∀ n, f t n = g t n) : Jet T k g := by
  cases k with
  | zero => exact hf.rapid.congr he
  | succ _ =>
    obtain ⟨h, f', hd, h'⟩ := hf
    refine ⟨h.congr he, f', ?_, h'⟩
    intro t ht n
    refine (hd t ht n).congr_of_eventuallyEq ?_ (he t ht n).symm
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
      with s hs hsT using (he s ⟨hs, hsT⟩ n).symm

theorem Jet.add (hf : Jet T k f) (hg : Jet T k g) :
    Jet T k (fun t n => f t n + g t n) := by
  induction k generalizing f g with
  | zero => exact RapidOn.add hf hg
  | succ _ ih =>
    obtain ⟨ha, f', hd, h'⟩ := hf
    obtain ⟨hb, g', hdg, hg'⟩ := hg
    exact ⟨ha.add hb, _, fun t ht n => (hd t ht n).add (hdg t ht n), ih h' hg'⟩

theorem Jet.const_mul (hf : Jet T k f) (b : ℝ) :
    Jet T k (fun t n => b * f t n) := by
  induction k generalizing f with
  | zero => exact RapidOn.const_mul hf b
  | succ _ ih =>
    obtain ⟨ha, f', hd, h'⟩ := hf
    exact ⟨ha.const_mul b, _, fun t ht n => (hd t ht n).const_mul b, ih h'⟩

theorem Jet.mul_freq (hf : Jet T k f) : Jet T k (fun t n => freq n * f t n) := by
  induction k generalizing f with
  | zero => exact RapidOn.mul_freq hf
  | succ _ ih =>
    obtain ⟨ha, f', hd, h'⟩ := hf
    exact ⟨ha.mul_freq, _, fun t ht n => (hd t ht n).const_mul _, ih h'⟩

theorem Jet.mul (hf : Jet T k f) (hg : Jet T k g) :
    Jet T k (fun t n => f t n * g t n) := by
  induction k generalizing f g with
  | zero => exact RapidOn.mul hf hg
  | succ _ ih =>
    have ha₀ := hf.lower
    have hb₀ := hg.lower
    obtain ⟨ha, f', hd, h'⟩ := hf
    obtain ⟨hb, g', hdg, hg'⟩ := hg
    exact ⟨ha.mul hb, _, fun t ht n => (hd t ht n).mul (hdg t ht n),
      (ih h' hb₀).add (ih ha₀ hg')⟩

/-- In a product with a coefficient formed by summing modes, keep
the factor at the output frequency outside the sum. -/
theorem Jet.tsum_mul (hf : Jet T k f) (hg : Jet T k g) :
    Jet T k (fun t n => (∑' i, f t i) * g t n) := by
  induction k generalizing f g with
  | zero => exact RapidOn.tsum_mul hf hg
  | succ _ ih =>
    have ha₀ := hf.lower
    have hb₀ := hg.lower
    obtain ⟨ha, f', hd, h'⟩ := hf
    obtain ⟨hb, g', hdg, hg'⟩ := hg
    exact ⟨ha.tsum_mul hb, _,
      fun t ht n => (ha.hasDerivWithinAt_tsum h'.rapid hd t ht).mul (hdg t ht n),
      (ih h' hb₀).add (ih ha₀ hg')⟩

private theorem Jet.force (hf : Jet T k f) (b : ℝ) :
    Jet T k (fun t n => -(freq n) * (b + modalStrain f t) * f t n) := by
  have hs : Jet T k (fun t n => f t n ^ 2) := by
    simpa only [sq] using hf.mul hf
  apply (((hf.const_mul b).add (hs.tsum_mul hf)).mul_freq.const_mul (-1)).congr
  intro t _ n
  unfold modalStrain
  ring

private theorem all_jets {b : ℝ} {x v : ℝ → ℕ → ℝ}
    (h : ModalSolution b T x v) (k : ℕ) : Jet T k x ∧ Jet T k v := by
  induction k with
  | zero => exact ⟨h.rapidX, h.rapidV⟩
  | succ _ ih =>
    exact ⟨⟨h.rapidX, _, h.dx, ih.2.mul_freq⟩, ⟨h.rapidV, _, h.dv, ih.1.force b⟩⟩

private def timeDeriv (f : ℝ → ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  derivWithin (fun s => f s n) (Ici 0) t

private theorem Jet.timeDeriv_step (hf : Jet T (k + 1) f) :
    Derives T f (timeDeriv f) ∧ Jet T k (timeDeriv f) := by
  obtain ⟨_, f', hd, h'⟩ := hf
  have he : ∀ t ∈ Ico 0 T, ∀ n, f' t n = timeDeriv f t n :=
    fun t ht n => ((hd t ht n).derivWithin (uniqueDiffOn_Ici 0 t ht.1)).symm
  refine ⟨?_, h'.congr he⟩
  intro t ht n
  rw [← he t ht n]
  exact hd t ht n

private def tower (f : ℝ → ℕ → ℝ) : ℕ → ℝ → ℕ → ℝ
  | 0 => f
  | j + 1 => timeDeriv (tower f j)

private theorem tower_jets (hf : ∀ k, Jet T k f) (j k : ℕ) : Jet T k (tower f j) := by
  induction j generalizing k with
  | zero => exact hf k
  | succ _ ih => exact (ih (k + 1)).timeDeriv_step.2

private theorem tower_step (hf : ∀ k, Jet T k f) (j : ℕ) :
    Derives T (tower f j) (tower f (j + 1)) :=
  (tower_jets hf j 1).timeDeriv_step.1

/-- Assemble finite towers into a single sequence of derivatives.
At each step uniqueness on the closed half-line identifies the next entry. -/
theorem derivative_tower (hf : ∀ k, Jet T k f) :
    ∃ F : ℕ → ℝ → ℕ → ℝ, F 0 = f ∧ (∀ k, RapidOn T (F k)) ∧
      ∀ k, Derives T (F k) (F (k + 1)) :=
  ⟨tower f, rfl, fun k => (tower_jets hf k 0).rapid, tower_step hf⟩

private theorem smooth_tower (F : ℕ → ℝ → ℝ)
    (hF : ∀ j, ∀ t ∈ Ico 0 T, HasDerivWithinAt (F j) (F (j + 1) t) (Ici 0) t) :
    ContDiffOn ℝ ∞ (F 0) (Ico 0 T) := by
  have hd (j : ℕ) (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt (F j) (F (j + 1) t) (Ico 0 T) t :=
    (hF j t ht).mono Ico_subset_Ici_self
  rw [contDiffOn_infty]
  intro m
  suffices ∀ j, ContDiffOn ℝ m (F j) (Ico 0 T) from this 0
  induction m with
  | zero =>
    intro j
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun t ht => (hd j t ht).continuousWithinAt
  | succ m ih =>
    intro j
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 T)]
    refine ⟨fun t ht => (hd j t ht).differentiableWithinAt, by simp, ?_⟩
    exact (ih (j + 1)).congr fun t ht =>
      (hd j t ht).derivWithin (uniqueDiffOn_Ico 0 T t ht)

theorem contDiffOn_component (hf : ∀ k, Jet T k f) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t => f t n) (Ico 0 T) :=
  smooth_tower (fun j t => tower f j t n) fun j t ht => tower_step hf j t ht n

theorem contDiffOn_tsum (hf : ∀ k, Jet T k f) :
    ContDiffOn ℝ ∞ (fun t => ∑' n, f t n) (Ico 0 T) :=
  smooth_tower (fun j t => ∑' n, tower f j t n) fun j =>
    (tower_jets hf j 0).rapid.hasDerivWithinAt_tsum
      (tower_jets hf (j + 1) 0).rapid (tower_step hf j)

theorem contDiffOn_modalStrain (hf : ∀ k, Jet T k f) :
    ContDiffOn ℝ ∞ (modalStrain f) (Ico 0 T) := by
  refine contDiffOn_tsum (f := fun t n => f t n ^ 2) ?_
  intro k
  simpa only [sq] using (hf k).mul (hf k)

end TimeJet

open TimeJet in
/-- Both components of a rapidly decreasing modal solution have derivatives
of every order, with the same local summability at all polynomial weights. -/
theorem ModalSolution.derivatives {b : ℝ} {x v : ℝ → ℕ → ℝ}
    (h : ModalSolution b T x v) :
    ∃ X V : ℕ → ℝ → ℕ → ℝ, X 0 = x ∧ V 0 = v ∧
      (∀ k, RapidOn T (X k)) ∧ (∀ k, RapidOn T (V k)) ∧
      (∀ k, ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => X k s n)
        (X (k + 1) t n) (Ici 0) t) ∧
      (∀ k, ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => V k s n)
        (V (k + 1) t n) (Ici 0) t) := by
  obtain ⟨X, hX, hRX, hDX⟩ := derivative_tower fun k => (all_jets h k).1
  obtain ⟨V, hV, hRV, hDV⟩ := derivative_tower fun k => (all_jets h k).2
  exact ⟨X, V, hX, hV, hRX, hRV, hDX, hDV⟩

/-- Every coordinate is smooth up to the initial time. -/
theorem ModalSolution.contDiffOn_pair {b : ℝ} {x v : ℝ → ℕ → ℝ}
    (h : ModalSolution b T x v) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t => x t n) (Ico 0 T) ∧ ContDiffOn ℝ ∞ (fun t => v t n) (Ico 0 T) :=
  ⟨TimeJet.contDiffOn_component (fun k => (TimeJet.all_jets h k).1) n,
   TimeJet.contDiffOn_component (fun k => (TimeJet.all_jets h k).2) n⟩

/-- Smoothness of the scalar squared norm that enters the wave speed. -/
theorem ModalSolution.contDiffOn_modalStrain {b : ℝ} {x v : ℝ → ℕ → ℝ}
    (h : ModalSolution b T x v) : ContDiffOn ℝ ∞ (modalStrain x) (Ico 0 T) :=
  TimeJet.contDiffOn_modalStrain fun k => (TimeJet.all_jets h k).1

end Kirchhoff
