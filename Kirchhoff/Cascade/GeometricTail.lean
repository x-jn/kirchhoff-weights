module

public import Kirchhoff.Cascade.WeightedProfiles
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Equiv

@[expose] public section

/-!
# Geometric convergence near a hyperbolic marked return

In the eigenbasis the error at a sufficiently late return is bounded
by a strict fraction of the largest of three consecutive errors.
A violation of the corresponding one-step decay estimate would force
strict growth at all subsequent times. This argument works on either
tail and retains any exponent strictly below the spectral gap.
-/

noncomputable section

namespace Kirchhoff.Cascade.UniformInverse.Profile

open Set Filter
open scoped Topology

private theorem grow_next {q x y z : ℝ} (hq : q < 1)
    (h : y ≤ q * max x (max y z)) (hxy : q * x < y) (hx : 0 ≤ q * x) :
    y < z := by
  by_contra! hz
  rw [max_eq_left hz] at h
  rcases le_total x y with h₁ | h₁
  · rw [max_eq_right h₁] at h
    exact (mul_lt_of_lt_one_left (hx.trans_lt hxy) hq).not_ge h
  · rw [max_eq_left h₁] at h
    exact hxy.not_ge h

/-- A discrete maximum principle for errors on a half-line. -/
theorem three_point_decay {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    (ht : Tendsto g atTop (𝓝 0)) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (h : ∀ᶠ n in atTop, g (n + 1) ≤ q * max (g n) (max (g (n + 1)) (g (n + 2)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, g n ≤ C * q^n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h

  have step (n : ℕ) (hn : N ≤ n) : g (n+1) ≤ q * g n := by
    by_contra! hbig
    have hgrow (k : ℕ) : g (n+1) ≤ g (n+k+1) ∧ q * g (n+k) < g (n+k+1) := by
      induction k with
      | zero => exact ⟨le_rfl, hbig⟩
      | succ k ih =>
        have hi := grow_next hq' (hN (n+k) (by omega)) ih.2 (mul_nonneg hq.le (hg _))
        rw [← Nat.add_assoc n k 1]
        exact ⟨ih.1.trans hi.le, (mul_le_of_le_one_left (hg _) hq'.le).trans_lt hi⟩
    have hpos := (mul_nonneg hq.le (hg _)).trans_lt hbig
    obtain ⟨m,hm⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hpos))
    exact (hm (n+m+1) (by omega)).not_ge (hgrow m).1
  refine ⟨g N / q^N, div_nonneg (hg _) (pow_nonneg hq.le _), ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  induction n, hn using Nat.le_induction with
  | base => rw [div_mul_cancel₀ _ (pow_pos hq _).ne']
  | succ n hn ih =>
    refine (step n hn).trans ((mul_le_mul_of_nonneg_left ih hq.le).trans_eq ?_)
    rw [pow_succ]
    ring

variable {J : Type*} [Fintype J] {u s : J → ℝ} {μ ν : ℝ}

omit [Fintype J] in
/-- Shrinking the gap leaves room for nonlinear error. -/
theorem Gap.mono (h : Gap ν u s) (hμ : μ ≤ ν) : Gap μ u s :=
  fun j => ⟨(Real.exp_le_exp.mpr hμ).trans (h j).1,
    (h j).2.trans (Real.exp_le_exp.mpr (neg_le_neg hμ))⟩


/-- Stable components are controlled by the preceding point and unstable
components by the next. Both inequalities tolerate a relative error. -/
theorem Gap.middle_bound (h : Gap ν u s) (hμ : 0 < μ) (hm : μ < ν)
    {x y z : Space J}
    (hx : ‖y - diagonal u s x‖ ≤ (Real.exp (-μ) - Real.exp (-ν)) * ‖x‖)
    (hy : ‖z - diagonal u s y‖ ≤ (Real.exp (-μ) - Real.exp (-ν)) * ‖y‖) :
    ‖y‖ ≤ Real.exp (-μ) * max ‖x‖ (max ‖y‖ ‖z‖) := by
  let M := max ‖x‖ (max ‖y‖ ‖z‖)
  let δ := Real.exp (-μ) - Real.exp (-ν)
  have hd : 0 ≤ δ := sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hm.le))
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  have hX : ‖x‖ ≤ M := le_max_left _ _
  have hY : ‖y‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hZ : ‖z‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have he : Real.exp (-ν) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hμ.trans hm).le)
  have hw : ‖diagonal u s y‖ ≤ M + δ * M := by
    calc
      _ ≤ ‖z‖ + ‖diagonal u s y - z‖ := by
        linarith [norm_sub_norm_le (diagonal u s y) z]
      _ ≤ _ := by
        rw [norm_sub_rev]
        exact add_le_add hZ (hy.trans (mul_le_mul_of_nonneg_left hY hd))
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le hM)).mpr
  intro j
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
  constructor
  · have hu : Real.exp ν * |(y j).1| ≤ M + δ * M := by
      calc
        _ ≤ |u j| * |(y j).1| := mul_le_mul_of_nonneg_right (h j).1 (abs_nonneg _)
        _ = |(diagonal u s y j).1| := (abs_mul _ _).symm
        _ ≤ _ := (coord_le _ _).1.trans hw
    calc
      _ = Real.exp (-ν) * (Real.exp ν * |(y j).1|) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-ν) * (M + δ * M) := mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
      _ ≤ Real.exp (-ν) * M + δ * M := by
        rw [mul_add]
        exact add_le_add le_rfl (mul_le_of_le_one_left (mul_nonneg hd hM) he)
      _ = _ := by unfold δ M; ring
  · have he' : |(y j).2 - s j * (x j).2| ≤ δ * M :=
      (coord_le (y - diagonal u s x) j).2.trans
        (hx.trans (mul_le_mul_of_nonneg_left hX hd))
    calc
      _ ≤ |(y j).2 - s j * (x j).2| + |s j * (x j).2| := by
        simpa using abs_add_le ((y j).2 - s j * (x j).2) (s j * (x j).2)
      _ ≤ δ * M + Real.exp (-ν) * M := by
        rw [abs_mul]
        exact add_le_add he' (mul_le_mul (h j).2 ((coord_le x j).2.trans hX)
          (abs_nonneg _) (Real.exp_pos _).le)
      _ = _ := by unfold δ M; ring


/-- A half-orbit may be indexed in either direction. -/
theorem Gap.geometric_in_frame (h : Gap ν u s) (hμ : 0 < μ) (hm : μ < ν)
    {G : Space J → Space J} (hf : G 0 = 0) (hd : HasFDerivAt G (diagonal u s) 0)
    {w : ℕ → Space J} (hw : Tendsto w atTop (𝓝 0))
    (hstep : (∀ᶠ n in atTop, G (w n) = w (n+1)) ∨
      (∀ᶠ n in atTop, G (w (n+1)) = w n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ‖w n‖ ≤ C * Real.exp (-μ)^n := by
  have hδ : 0 < Real.exp (-μ) - Real.exp (-ν) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hm))
  have he := hw.eventually (hd.isLittleO.bound hδ)
  simp only [hf, sub_zero] at he
  apply three_point_decay (fun n => norm_nonneg (w n)) (by simpa using hw.norm)
    (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hμ))
  rcases hstep with hstep | hstep
  · filter_upwards [he, (tendsto_add_atTop_nat 1).eventually he, hstep,
      (tendsto_add_atTop_nat 1).eventually hstep] with n hn hn' h₁ h₂
    rw [h₁] at hn
    rw [h₂] at hn'
    exact h.middle_bound hμ hm hn hn'
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually he,
      (tendsto_add_atTop_nat 2).eventually he, hstep,
      (tendsto_add_atTop_nat 1).eventually hstep] with n hn hn' h₁ h₂
    rw [h₁] at hn
    change G (w (n+2)) = _ at h₂
    rw [h₂] at hn'
    simpa only [max_assoc, max_comm, max_left_comm] using h.middle_bound hμ hm hn' hn


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : V → V} {p : V} {E : Space J ≃L[ℝ] V}

private theorem recenter_derivative (hd : DifferentiableAt ℝ F p)
    (hD : ∀ x, fderiv ℝ F p (E x) = E (diagonal u s x)) :
    HasFDerivAt (fun x => E.symm (F (p + E x) - p)) (diagonal u s) 0 := by
  have hder : HasFDerivAt F (fderiv ℝ F p) (p + E 0) := by
    rw [map_zero, add_zero]
    exact hd.hasFDerivAt
  have hi := ((hder.comp (0 : Space J) (E.hasFDerivAt.const_add p)).sub_const p)
  have hh := E.symm.hasFDerivAt.comp (0 : Space J) hi
  have he : E.symm.toContinuousLinearMap.comp ((fderiv ℝ F p).comp
      E.toContinuousLinearMap) = diagonal u s := by
    apply ContinuousLinearMap.ext
    intro x
    change E.symm (fderiv ℝ F p (E x)) = _
    rw [hD, E.symm_apply_apply]
  rw [← he]
  exact hh

/-- Mere convergence of a forward or backward sequence of iterates of a
map differentiable at a hyperbolic fixed point implies geometric convergence. -/
theorem Gap.geometric (h : Gap ν u s) (hμ : 0 < μ) (hm : μ < ν)
    (hf : F p = p) (hd : DifferentiableAt ℝ F p)
    (hD : ∀ x, fderiv ℝ F p (E x) = E (diagonal u s x))
    {w : ℕ → V} (hw : Tendsto w atTop (𝓝 p))
    (hstep : (∀ᶠ n in atTop, F (w n) = w (n+1)) ∨
      (∀ᶠ n in atTop, F (w (n+1)) = w n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ‖w n - p‖ ≤ C * Real.exp (-μ)^n := by
  let G := fun x => E.symm (F (p + E x) - p)
  let z := fun n => E.symm (w n - p)
  have hG : G 0 = 0 := by simp [G, hf]
  have hz : Tendsto z atTop (𝓝 0) := by
    have ht := E.symm.continuous.continuousAt.tendsto.comp (hw.sub_const p)
    simpa only [sub_self, map_zero] using! ht
  have hstep' : (∀ᶠ n in atTop, G (z n) = z (n+1)) ∨
      (∀ᶠ n in atTop, G (z (n+1)) = z n) := by
    rcases hstep with h₁ | h₂
    · left
      filter_upwards [h₁] with n hn
      simp [z, G, hn]
    · right
      filter_upwards [h₂] with n hn
      simp [z, G, hn]
  obtain ⟨C,hC,hz'⟩ := h.geometric_in_frame hμ hm hG (recenter_derivative hd hD) hz hstep'
  refine ⟨‖E.toContinuousLinearMap‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  filter_upwards [hz'] with n hn
  rw [mul_assoc]
  calc
    _ = ‖E (z n)‖ := by rw [show E (z n) = w n - p from E.apply_symm_apply _]
    _ ≤ ‖E.toContinuousLinearMap‖ * ‖z n‖ := E.toContinuousLinearMap.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (norm_nonneg _)


variable {z : ℤ → V} {A : ℤ → V →L[ℝ] V}

/-- The left half-line of a connection supplies the complete marked
variational profile in its actual eigenframe. -/
theorem Gap.atMark_left (h : Gap ν u s) (hμ : 0 < μ) (hm : μ < ν)
    (hf : F p = p) (hd : ContDiffAt ℝ 2 F p)
    (hD : ∀ x, fderiv ℝ F p (E x) = E (diagonal u s x))
    (hz : Tendsto z atBot (𝓝 p)) (hstep : ∀ᶠ i in atBot, F (z i) = z (i+1))
    (hA : ∀ᶠ i in atBot, A i = fderiv ℝ F (z i)) : AtMark A E atBot μ := by
  let w := fun n : ℕ => z (-(n:ℤ))
  have ht : Tendsto (fun n : ℕ => -(n:ℤ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hs : ∀ᶠ n in atTop, F (w (n+1)) = w n := by
    filter_upwards [(ht.comp (tendsto_add_atTop_nat 1)).eventually hstep] with n hn
    change F (w (n+1)) = z (-((n+1:ℕ):ℤ)+1) at hn
    rwa [show -((n+1:ℕ):ℤ)+1 = -(n:ℤ) by omega] at hn
  obtain ⟨C, _, he⟩ := h.geometric hμ hm hf (hd.differentiableAt (by norm_num)) hD
    (hz.comp ht) (.inr hs)
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine ⟨F,p,z,C,u,s,hf,hd,h.mono hm.le,hD,?_,hA⟩
  filter_upwards [eventually_le_atBot (-(N:ℤ))] with i hi
  let n := (-i).toNat
  have hn : i = -(n:ℤ) := by unfold n; omega
  rw [hn, show distance (-(n:ℤ)) = (n:ℝ) by simp [distance], mul_comm (-μ),
    Real.exp_natCast_mul]
  exact hN n (by unfold n; omega)


/-- The right half-line starts one step after the central flight. -/
theorem Gap.atMark_right (h : Gap ν u s) (hμ : 0 < μ) (hm : μ < ν)
    (hf : F p = p) (hd : ContDiffAt ℝ 2 F p)
    (hD : ∀ x, fderiv ℝ F p (E x) = E (diagonal u s x))
    (hz : Tendsto z atTop (𝓝 p)) (hstep : ∀ᶠ i in atTop, F (z i) = z (i+1))
    (hA : ∀ᶠ i in atTop, A i = fderiv ℝ F (z i)) : AtMark A E atTop μ := by
  let w := fun n : ℕ => z ((n:ℤ)+1)
  have ht : Tendsto (fun n : ℕ => (n:ℤ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hs : ∀ᶠ n in atTop, F (w n) = w (n+1) := by
    filter_upwards [ht.eventually hstep] with n hn
    change F (w n) = z ((n:ℤ)+1+1) at hn
    rwa [show (n:ℤ)+1+1 = ((n+1:ℕ):ℤ)+1 by omega] at hn
  obtain ⟨C, _, he⟩ := h.geometric hμ hm hf (hd.differentiableAt (by norm_num)) hD
    (hz.comp ht) (.inl hs)
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine ⟨F,p,z,C,u,s,hf,hd,h.mono hm.le,hD,?_,hA⟩
  filter_upwards [eventually_ge_atTop ((N:ℤ)+1)] with i hi
  let n := (i-1).toNat
  have hn : i = (n:ℤ)+1 := by unfold n; omega
  rw [hn, show distance ((n:ℤ)+1) = (n:ℝ) by simp [distance, show ¬(n:ℤ)+1 ≤ 0 by omega],
    mul_comm (-μ), Real.exp_natCast_mul]
  exact hN n (by unfold n; omega)

end Kirchhoff.Cascade.UniformInverse.Profile
