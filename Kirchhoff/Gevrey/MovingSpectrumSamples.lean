module

public import Kirchhoff.Gevrey.MovingSpectrumControl

@[expose] public section

/-!
# Quantitative angle and divisor comparison at paired returns

The departure from the nominal connecting transfer is measured in operator
norm. Removing the nominal tail and restoring the limiting return gives
a Lipschitz estimate with one additional term for unequal cut depths.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MovingSpectrum

open Cascade Cascade.Directions Filter
open scoped Topology

/-- The corrected matrix at a return indexed from its cut. -/
def sample (d : HalfStay.Data) (j : ℕ) (A : Op) : Op :=
  A * adjugate (d.A j) * d.target

variable {d : HalfStay.Data} {A B : Op} {j k : ℕ} {C δ D γ : ℝ}

theorem sample_nominal (hd : HalfStay.Valid d) (j : ℕ) : sample d j (d.A j) = d.target := by
  rw [sample, mul_adjugate (hd.det j), one_mul]

theorem sample_det (hd : HalfStay.Valid d) (j : ℕ) (hA : A.det = 1) :
    (sample d j A).det = 1 := by
  have det_mul (T V : Op) : (T*V).det = T.det * V.det := by
    change LinearMap.det (T * V).toLinearMap = _
    rw [ContinuousLinearMap.toLinearMap_mul, map_mul]
  rw [sample, det_mul, det_mul, hA,
    det_adjugate, hd.det, hd.target_unit, one_mul, one_mul]

theorem continuous_sample (d : HalfStay.Data) (j : ℕ) : Continuous (sample d j) :=
  (continuous_id.mul continuous_const).mul continuous_const

theorem sample_dist (hj : ‖d.A j‖ ≤ D) (hu : ‖d.target‖ ≤ D) (A B : Op) :
    ‖sample d j A - sample d j B‖ ≤ D^2 * ‖A-B‖ := by
  have hp := (norm_nonneg _).trans hu
  rw [sample, sample, ← sub_mul, ← sub_mul]
  refine (norm_mul_le _ _).trans ?_
  have hh := (norm_mul_le (A-B) (adjugate (d.A j))).trans
    (mul_le_mul_of_nonneg_left ((norm_adjugate _).le.trans hj) (norm_nonneg _))
  exact (mul_le_mul hh hu (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem sample_depth (hb : ‖B‖ ≤ D) (hu : ‖d.target‖ ≤ D) (j k : ℕ) :
    ‖sample d j B - sample d k B‖ ≤ D^2 * ‖d.A j - d.A k‖ := by
  have hp := (norm_nonneg _).trans hu
  rw [sample, sample, ← sub_mul, ← mul_sub, ← adjugate_sub]
  refine (norm_mul_le _ _).trans ?_
  have hh := (norm_mul_le B (adjugate (d.A j - d.A k))).trans
    (mul_le_mul hb (norm_adjugate _).le (norm_nonneg _) hp)
  exact (mul_le_mul hh hu (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem sample_compare (hj : ‖d.A j‖ ≤ D) (hu : ‖d.target‖ ≤ D) (hb : ‖B‖ ≤ D) :
    ‖sample d j A - sample d k B‖ ≤ D^2 * (‖A-B‖ + ‖d.A j-d.A k‖) := by
  rw [mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (sample d j B) _).trans
    (add_le_add (sample_dist hj hu A B) (sample_depth hb hu j k))

/-- One tolerance and one error constant suffice on a recorded half. -/
structure Samples (d : HalfStay.Data) (δ C : ℝ) : Prop where
  valid : HalfStay.Valid d
  radius : 0 < δ
  one : 1 ≤ C
  angle : ∀ {A B : Op} {j k : ℕ}, ‖A - d.A j‖ ≤ δ → ‖B - d.A k‖ ≤ δ →
    |Elliptic.angle (sample d j A) - Elliptic.angle (sample d k B)| ≤
      C * (‖A-B‖ + ‖d.A j-d.A k‖)
  divisor : ∀ {A B : Op} {j : ℕ}, ‖A - d.A j‖ ≤ δ → ‖B - d.A j‖ ≤ δ →
    ‖|root (sample d j A)| - |root (sample d j B)|‖ ≤ C * ‖A-B‖

theorem Samples.angle_same (h : Samples d δ C) (ha : ‖A - d.A j‖ ≤ δ) (hb : ‖B - d.A j‖ ≤ δ) :
    |Elliptic.angle (sample d j A) - Elliptic.angle (sample d j B)| ≤ C * ‖A-B‖ := by
  simpa only [sub_self, norm_zero, add_zero] using h.angle ha hb

theorem Samples.angle_close (h : Samples d δ C) (ha : ‖A - d.A j‖ ≤ δ) :
    |Elliptic.angle (sample d j A) - Elliptic.angle d.U| ≤ C * ‖A - d.A j‖ := by
  have he := h.angle_same ha (show ‖d.A j - d.A j‖ ≤ δ by simpa using h.radius.le)
  rw [sample_nominal h.valid,angle_target h.valid] at he
  exact he

theorem Samples.divisor_close (h : Samples d δ C) (ha : ‖A - d.A j‖ ≤ δ) :
    ‖|root (sample d j A)| - |d.limit.b|‖ ≤ C * ‖A - d.A j‖ := by
  have he := h.divisor ha (show ‖d.A j - d.A j‖ ≤ δ by simpa using h.radius.le)
  rw [sample_nominal h.valid, root_limit h.valid] at he
  exact he


theorem samples_exist (hd : HalfStay.Valid d) : ∃ δ C, Samples d δ C := by
  obtain ⟨r,c,hc⟩ := parameters_local (nonparabolic hd)
  obtain ⟨D,q,hD,hq,hq',hdec⟩ := hd.tail
  let M := ‖d.target‖ + D + 1
  have hm : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg d.target]
  have hp := zero_lt_one.trans_le hm
  have hm' : ‖d.target‖ ≤ M := by dsimp [M]; linarith
  have hA (j : ℕ) : ‖d.A j‖ ≤ M-1 := by
    have he := (hdec j).trans (mul_le_of_le_one_right hD (pow_le_one₀ hq hq'.le))
    exact (norm_le_norm_sub_add (d.A j) d.target).trans (by dsimp [M]; linarith)
  let δ := min 1 (r / M^2)
  have hr := hc.radius
  have hδ : 0 < δ := by unfold δ; positivity
  have hclose {A : Op} {j : ℕ} (ha : ‖A-d.A j‖ ≤ δ) : ‖sample d j A - d.target‖ ≤ r := by
    have he := sample_dist ((hA j).trans (sub_le_self M zero_le_one)) hm' A (d.A j)
    rw [sample_nominal hd] at he
    exact he.trans ((le_div_iff₀' (by positivity : 0 < M^2)).mp
      (ha.trans (min_le_right ..)))
  refine ⟨δ,c*M^2,hd,hδ,one_le_mul_of_one_le_of_one_le hc.one (one_le_pow₀ hm),?_,?_⟩
  · intro A B j k ha hb
    have hB := (norm_le_norm_sub_add B (d.A k)).trans
      (add_le_add (hb.trans (min_le_left ..)) (hA k))
    have he := sample_compare (A := A) ((hA j).trans (sub_le_self M zero_le_one)) hm'
      (hB.trans (show 1 + (M-1) ≤ M by linarith)) (k := k)
    rw [mul_assoc c]
    exact (hc.angle (hclose ha) (hclose hb)).trans
      (mul_le_mul_of_nonneg_left he (zero_le_one.trans hc.one))
  · intro A B j ha hb
    rw [mul_assoc c]
    exact (hc.abs_divisor (hclose ha) (hclose hb)).trans
      (mul_le_mul_of_nonneg_left
        (sample_dist ((hA j).trans (sub_le_self M zero_le_one)) hm' A B)
        (zero_le_one.trans hc.one))

theorem Samples.mono (h : Samples d δ C) (hp : 0 < γ) (hδ : γ ≤ δ) (hC : C ≤ D) :
    Samples d γ D where
  valid := h.valid
  radius := hp
  one := h.one.trans hC
  angle := fun {_ _ _ _} ha hb => (h.angle (ha.trans hδ) (hb.trans hδ)).trans
    (mul_le_mul_of_nonneg_right hC (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  divisor := fun {_ _ _} ha hb => (h.divisor (ha.trans hδ) (hb.trans hδ)).trans
    (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

theorem samples_uniform {p : HalfStay.Route} {K : ℕ} (h : p.Returns K)
    (hs : (p.recorded K).Finite) :
    ∃ δ C : ℝ, 0 < δ ∧ 1 ≤ C ∧ ∀ d ∈ p.recorded K, Samples d δ C := by
  have he : ∀ᶠ c : ℝ in atTop, ∀ d ∈ p.recorded K, Samples d c⁻¹ c := by
    apply (eventually_all_finite hs).mpr
    intro d hd
    obtain ⟨r,c,hc⟩ := samples_exist (h.mem hd)
    filter_upwards [eventually_ge_atTop c, eventually_ge_atTop r⁻¹] with B hb hr
    have hp := zero_lt_one.trans_le (hc.one.trans hb)
    exact hc.mono (inv_pos.mpr hp) ((inv_le_comm₀ hp hc.radius).mpr hr) hb
  obtain ⟨c,hc,hp⟩ := ((eventually_ge_atTop (1:ℝ)).and he).exists
  exact ⟨c⁻¹,c,inv_pos.mpr (zero_lt_one.trans_le hc),hc,hp⟩

end Kirchhoff.Gevrey.MovingSpectrum
