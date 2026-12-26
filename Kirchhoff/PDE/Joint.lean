module

public import Kirchhoff.PDE.Series
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-! # Joint smoothness of the reconstructed wave

Differentiation is within convex sets. In particular no extension of the modes through
the initial time is needed. Every mixed derivative has an absolutely summable
majorant on a closed time interval before the terminal time.
-/

noncomputable section

namespace Kirchhoff

open Set Filter
open scoped Topology ContDiff

/-- A derivative test for series on a convex set, valid also on its boundary. -/
theorem hasFDerivWithinAt_tsum_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {x : E} {u : ℕ → ℝ}
    {f : ℕ → E → ℝ} {f' : ℕ → E → E →L[ℝ] ℝ}
    (hs : Convex ℝ s) (hu : Summable u)
    (hf : ∀ n y, y ∈ s → HasFDerivWithinAt (f n) (f' n y) s y)
    (hb : ∀ n y, y ∈ s → ‖f' n y‖ ≤ u n)
    (hsum : ∀ y ∈ s, Summable fun n => f n y) (hx : x ∈ s) :
    HasFDerivWithinAt (fun y => ∑' n, f n y) (∑' n, f' n x) s x := by
  let err (y : E) (n : ℕ) := ‖y - x‖⁻¹ * (f n y - f n x - f' n x (y - x))
  have hlim (n : ℕ) : Tendsto (fun y => err y n) (𝓝[s] x) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [err, norm_mul, norm_inv, norm_norm] using
      hasFDerivWithinAt_iff_tendsto.mp (hf n x hx)
  have hbound : ∀ᶠ y in 𝓝[s] x, ∀ n, ‖err y n‖ ≤ u n + u n := by
    filter_upwards [self_mem_nhdsWithin] with y hy n
    have h0 : 0 ≤ u n := (norm_nonneg _).trans (hb n x hx)
    have hd := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (hf n) (hb n) hx hy
    have hm := ((f' n x).le_opNorm (y - x)).trans
      (mul_le_mul_of_nonneg_right (hb n x hx) (norm_nonneg _))
    simp only [err, norm_mul, norm_inv, norm_norm]
    by_cases h : y = x
    · simpa [h] using add_nonneg h0 h0
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))]
    exact (norm_sub_le _ _).trans ((add_le_add hd hm).trans_eq (by ring))
  have hlim' : Tendsto (fun y => ∑' n, err y n) (𝓝[s] x) (𝓝 0) := by
    simpa using (tendsto_tsum_of_dominated_convergence (f := err) (g := fun _ => 0)
      (hu.add hu) hlim hbound)
  have hder : Summable (fun n => f' n x) :=
    .of_norm_bounded hu (fun n => hb n x hx)
  rw [hasFDerivWithinAt_iff_tendsto]
  apply (tendsto_zero_iff_norm_tendsto_zero.mp hlim').congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  let L := ContinuousLinearMap.apply ℝ ℝ (y - x)
  have ha : Summable (fun n => f' n x (y - x)) := L.summable hder
  have he : (∑' n, f' n x) (y - x) = ∑' n, f' n x (y - x) := L.map_tsum hder
  simp only [err, tsum_mul_left, ((hsum y hy).sub (hsum x hx)).tsum_sub ha,
    (hsum y hy).tsum_sub (hsum x hx), norm_mul, norm_inv, norm_norm, he]

/-- Real-variable form of the derivative test, including one-sided derivatives. -/
theorem hasDerivWithinAt_tsum_of_convex {s : Set ℝ} {x : ℝ} {u : ℕ → ℝ}
    {f f' : ℕ → ℝ → ℝ} (hs : Convex ℝ s) (hu : Summable u)
    (hf : ∀ n y, y ∈ s → HasDerivWithinAt (f n) (f' n y) s y)
    (hb : ∀ n y, y ∈ s → ‖f' n y‖ ≤ u n)
    (hsum : ∀ y ∈ s, Summable fun n => f n y) (hx : x ∈ s) :
    HasDerivWithinAt (fun y => ∑' n, f n y) (∑' n, f' n x) s x := by
  simp_rw [hasDerivWithinAt_iff_hasFDerivWithinAt] at hf ⊢
  convert! hasFDerivWithinAt_tsum_of_convex hs hu hf ?_ hsum hx
  · exact (StrongDual.smulRightL ℝ ℝ ℝ 1).map_tsum <|
      .of_norm_bounded hu (fun n => hb n x hx)
  · simpa

namespace Joint

variable {T τ : ℝ} {X : ℕ → ℝ → ℕ → ℝ}

/-- The spatial derivative order is encoded by a phase shift of the sine. -/
def term (X : ℕ → ℝ → ℕ → ℝ) (k j n : ℕ) (p : ℝ × ℝ) : ℝ :=
  X k p.1 n / freq n * (Real.sqrt (2 / Real.pi) * freq n ^ j) *
    Real.sin (freq n * p.2 + j * (Real.pi / 2))

/-- The series for the derivative of order `k` in time and `j` in space. -/
def series (X : ℕ → ℝ → ℕ → ℝ) (k j : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑' n, term X k j n p

theorem series_zero (X : ℕ → ℝ → ℕ → ℝ) :
    series X 0 0 = Function.uncurry (reconstruct (X 0)) := by
  funext p
  apply tsum_congr
  intro n
  simp [term, sine, mul_assoc]

private abbrev strip (τ : ℝ) : Set (ℝ × ℝ) := Ico 0 τ ×ˢ univ

private abbrev dt := ContinuousLinearMap.fst ℝ ℝ ℝ
private abbrev dx := ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Summable bounds uniform up to any prescribed positive time below T. -/
theorem term_bound (hrapid : ∀ k, RapidOn T (X k)) (hτ : τ ∈ Ico 0 T) (k j : ℕ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n p, p ∈ (Icc 0 τ ×ˢ (univ : Set ℝ)) →
      ‖term X k j n p‖ ≤ u n := by
  obtain ⟨M, hM, hm⟩ := hrapid k τ hτ j
  refine ⟨_, hM.mul_left (Real.sqrt (2 / Real.pi)), ?_⟩
  intro n p hp
  have hf : 1 ≤ freq n := by simp [freq]
  have hf0 : 0 ≤ freq n := zero_le_one.trans hf
  have hc := Real.sqrt_nonneg (2 / Real.pi)
  simp only [term, norm_mul, norm_div, norm_pow, Real.norm_of_nonneg hf0,
    Real.norm_of_nonneg hc, Real.norm_eq_abs]
  calc
    _ ≤ |X k p.1 n| * (Real.sqrt (2 / Real.pi) * freq n ^ j) * 1 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) hf)
        (mul_nonneg hc (pow_nonneg hf0 _))) (Real.abs_sin_le_one _) (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) (mul_nonneg hc (pow_nonneg hf0 _)))
    _ = Real.sqrt (2 / Real.pi) * (freq n ^ j * |X k p.1 n|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hm p.1 hp.1 n) hc

theorem summable (hrapid : ∀ k, RapidOn T (X k)) {p : ℝ × ℝ} (hp : p.1 ∈ Ico 0 T)
    (k j : ℕ) : Summable (fun n => term X k j n p) := by
  obtain ⟨u, hu, hb⟩ := term_bound hrapid hp k j
  exact .of_norm_bounded hu (fun n => hb n p ⟨⟨hp.1, le_rfl⟩, mem_univ _⟩)

/-- Uniform convergence of every mixed series on the full spatial line. -/
theorem tendstoUniformlyOn_series (hrapid : ∀ k, RapidOn T (X k)) (hτ : τ ∈ Ico 0 T)
    (k j : ℕ) :
    TendstoUniformlyOn (fun (s : Finset ℕ) p => ∑ n ∈ s, term X k j n p)
      (series X k j) atTop (Icc 0 τ ×ˢ univ) := by
  obtain ⟨u, hu, hb⟩ := term_bound hrapid hτ k j
  exact tendstoUniformlyOn_tsum hu hb

private theorem term_deriv
    (hd : ∀ k, ∀ t ∈ Ico 0 T, ∀ n,
      HasDerivWithinAt (fun r => X k r n) (X (k+1) t n) (Ici 0) t)
    (hτ : τ ∈ Ico 0 T) (k j n : ℕ) (p : ℝ × ℝ) (hp : p ∈ strip τ) :
    HasFDerivWithinAt (term X k j n)
      (term X k (j+1) n p • dx + term X (k+1) j n p • dt) (strip τ) p := by
  have ha := (((hd k p.1 ⟨hp.1.1, hp.1.2.trans hτ.2⟩ n).div_const (freq n)).mul_const
    (Real.sqrt (2 / Real.pi) * freq n ^ j)).comp_hasFDerivWithinAt p
      (hasFDerivWithinAt_fst (𝕜 := ℝ) (s := strip τ)) (fun _ h => h.1.1)
  have hb := ((((hasDerivAt_id' p.2).const_mul (freq n)).add_const
    (j * (Real.pi / 2))).sin).comp_hasFDerivWithinAt p (hasFDerivWithinAt_snd (𝕜 := ℝ) (s := strip τ))
  convert! ha.fun_mul hb using 1
  simp only [term, Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ, smul_smul,
    mul_one, add_mul, one_mul, ← add_assoc, Real.sin_add_pi_div_two, dx, dt]
  congr 2 <;> ring

private theorem series_deriv_on_strip
    (hrapid : ∀ k, RapidOn T (X k))
    (hd : ∀ k, ∀ t ∈ Ico 0 T, ∀ n,
      HasDerivWithinAt (fun r => X k r n) (X (k+1) t n) (Ici 0) t)
    (hτ : τ ∈ Ico 0 T) (k j : ℕ) {p : ℝ × ℝ} (hp : p ∈ strip τ) :
    HasFDerivWithinAt (series X k j)
      (series X k (j+1) p • dx + series X (k+1) j p • dt) (strip τ) p := by
  obtain ⟨u, hu, hU⟩ := term_bound hrapid hτ k (j+1)
  obtain ⟨v, hv, hV⟩ := term_bound hrapid hτ (k+1) j
  have hb (n : ℕ) (q : ℝ × ℝ) (hq : q ∈ strip τ) :
      ‖term X k (j+1) n q • dx + term X (k+1) j n q • dt‖ ≤ u n * ‖dx‖ + v n * ‖dt‖ := by
    have hm : q ∈ Icc 0 τ ×ˢ (univ : Set ℝ) := ⟨Ico_subset_Icc_self hq.1, hq.2⟩
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hU n q hm) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hV n q hm) (norm_nonneg _))
  have hsum (q : ℝ × ℝ) (hq : q ∈ strip τ) (k j : ℕ) :
      Summable (fun n => term X k j n q) :=
    summable hrapid ⟨hq.1.1, hq.1.2.trans hτ.2⟩ k j
  have H := hasFDerivWithinAt_tsum_of_convex ((convex_Ico (0 : ℝ) τ).prod convex_univ)
    ((hu.mul_right ‖dx‖).add (hv.mul_right ‖dt‖)) (term_deriv hd hτ k j) hb
    (fun q hq => hsum q hq k j) hp
  rw [((hsum p hp k (j+1)).smul_const dx).tsum_add ((hsum p hp (k+1) j).smul_const dt),
    (hsum p hp k (j+1)).tsum_smul_const, (hsum p hp (k+1) j).tsum_smul_const] at H
  exact H

/-- The Fréchet derivative of each mixed series is obtained by increasing the
corresponding index. At time zero this is a right derivative. -/
theorem series_deriv
    (hrapid : ∀ k, RapidOn T (X k))
    (hd : ∀ k, ∀ t ∈ Ico 0 T, ∀ n,
      HasDerivWithinAt (fun r => X k r n) (X (k+1) t n) (Ici 0) t)
    (k j : ℕ) {p : ℝ × ℝ} (hp : p.1 ∈ Ico 0 T) :
    HasFDerivWithinAt (series X k j)
      (series X k (j+1) p • ContinuousLinearMap.snd ℝ ℝ ℝ +
       series X (k+1) j p • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (Ici 0 ×ˢ univ) p := by
  obtain ⟨a, ha, haT⟩ := exists_between hp.2
  apply (series_deriv_on_strip hrapid hd ⟨hp.1.trans ha.le, haT⟩ k j
    (p := p) ⟨⟨hp.1, ha⟩, mem_univ _⟩).mono_of_mem_nhdsWithin
  have h : {q : ℝ × ℝ | q.1 < a} ∈ 𝓝 p :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds ha
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h] with q hq hqa
  exact ⟨⟨hq.1, hqa⟩, hq.2⟩

/-- Simultaneous smoothness of every mixed series by induction on the
differentiability order, uniformly in both derivative indices. -/
theorem series_contDiffOn
    (hrapid : ∀ k, RapidOn T (X k))
    (hd : ∀ k, ∀ t ∈ Ico 0 T, ∀ n,
      HasDerivWithinAt (fun r => X k r n) (X (k+1) t n) (Ici 0) t)
    (k j : ℕ) : ContDiffOn ℝ ∞ (series X k j) (Ico 0 T ×ˢ univ) := by
  have hs : strip T ⊆ Ici 0 ×ˢ univ := fun _ h => ⟨h.1.1, h.2⟩
  rw [contDiffOn_infty]
  intro m
  induction m generalizing k j with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    intro p hp
    exact ((series_deriv hrapid hd k j hp.1).mono hs).continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      ((uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ)]
    exact ⟨by simp, _, ((ih k (j+1)).fun_smul (contDiffOn_const (c := dx))).add
      ((ih (k+1) j).fun_smul (contDiffOn_const (c := dt))),
      fun _ hp => (series_deriv hrapid hd k j hp.1).mono hs⟩

section

variable (hrapid : ∀ k, RapidOn T (X k))
    (hd : ∀ k, ∀ t ∈ Ico 0 T, ∀ n,
      HasDerivWithinAt (fun r => X k r n) (X (k+1) t n) (Ici 0) t)

include hrapid hd

theorem hasDerivWithinAt_time (k j : ℕ) {t : ℝ} (ht : t ∈ Ico 0 T) (y : ℝ) :
    HasDerivWithinAt (fun r => series X k j (r, y)) (series X (k+1) j (t, y)) (Ici 0) t := by
  have h := (series_deriv hrapid hd k j (p := (t, y)) ht).comp_hasDerivWithinAt t
    (t := Ici 0 ×ˢ univ)
    (((hasDerivAt_id' t).prodMk (hasDerivAt_const t y)).hasDerivWithinAt (s := Ici 0))
    (fun _ h => ⟨h, mem_univ _⟩)
  change HasDerivWithinAt _ (series X k (j+1) (t, y) * 0 + series X (k+1) j (t, y) * 1) _ _ at h
  simpa only [mul_zero, zero_add, mul_one, Function.comp_def] using h

theorem hasDerivAt_space (k j : ℕ) {t : ℝ} (ht : t ∈ Ico 0 T) (y : ℝ) :
    HasDerivAt (fun z => series X k j (t, z)) (series X k (j+1) (t, y)) y := by
  have h := (series_deriv hrapid hd k j (p := (t, y)) ht).comp_hasDerivAt y
    ((hasDerivAt_const y t).prodMk (hasDerivAt_id' y))
    (Eventually.of_forall fun _ => ⟨ht.1, mem_univ _⟩)
  change HasDerivAt _ (series X k (j+1) (t, y) * 1 + series X (k+1) j (t, y) * 0) _ at h
  simpa only [mul_zero, add_zero, mul_one, Function.comp_def] using h

/-- The limit of the differentiated series equals the actual mixed derivative,
including one-sided derivatives at the initial time. -/
theorem mixed_derivative (k j : ℕ) {t : ℝ} (ht : t ∈ Ico 0 T) (y : ℝ) :
    iteratedDerivWithin k (fun r => iteratedDeriv j (reconstruct (X 0) r) y) (Ici 0) t =
      series X k j (t, y) := by
  induction k generalizing t with
  | zero =>
    rw [iteratedDerivWithin_zero]
    induction j generalizing y with
    | zero => rw [iteratedDeriv_zero, series_zero]; rfl
    | succ j ih =>
      rw [iteratedDeriv_succ, funext ih]
      exact (hasDerivAt_space hrapid hd 0 j ht y).deriv
  | succ k ih =>
    rw [iteratedDerivWithin_succ]
    apply HasDerivWithinAt.derivWithin _ (uniqueDiffOn_Ici _ t ht.1)
    apply (hasDerivWithinAt_time hrapid hd k j ht y).congr_of_eventuallyEq _ (ih ht)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)] with r hr hrT
    exact ih ⟨hr, hrT⟩

/-- The finite sums of differentiated terms converge uniformly to each
mixed derivative on every closed time interval below the terminal time. -/
theorem tendstoUniformlyOn_mixed_derivative (k j : ℕ) (hτ : τ ∈ Ico 0 T) :
    TendstoUniformlyOn (fun (s : Finset ℕ) p => ∑ n ∈ s, term X k j n p)
      (fun p => iteratedDerivWithin k
        (fun r => iteratedDeriv j (reconstruct (X 0) r) p.2) (Ici 0) p.1)
      atTop (Icc 0 τ ×ˢ univ) := by
  apply (tendstoUniformlyOn_series hrapid hτ k j).congr_right
  intro p hp
  exact (mixed_derivative hrapid hd k j ⟨hp.1.1, hp.1.2.trans_lt hτ.2⟩ p.2).symm

end

end Joint

/-- The reconstructed displacement is smooth jointly in space and time on
the whole physical strip, including the initial time and both endpoints. -/
theorem reconstruct_contDiffOn {T : ℝ} {X : ℕ → ℝ → ℕ → ℝ}
    (hrapid : ∀ k, RapidOn T (X k))
    (hd : ∀ k, ∀ t ∈ Ico 0 T, ∀ n,
      HasDerivWithinAt (fun r => X k r n) (X (k+1) t n) (Ici 0) t) :
    ContDiffOn ℝ ∞ (Function.uncurry (reconstruct (X 0))) (Ico 0 T ×ˢ Icc 0 Real.pi) := by
  rw [← Joint.series_zero]
  exact (Joint.series_contDiffOn hrapid hd 0 0).mono (prod_mono_right (subset_univ _))

end Kirchhoff
