module

public import Weights.ClusterEvolution
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Damping.ClustersGenerator
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# The two-parameter Kirchhoff oscillator

The spectral parameter is (ω, 2√β γ(ω)). The reference case γ = 0
and general nonnegative damping use the same chronological
propagator. We extend the equation to all spectral parameters, then
evaluate it on the Borel graph of the actual damping.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set Real

abbrev Pair := ℝ × ℝ

def spectralParam (β : ℝ) (γ : ℝ → ℝ) (ω : ℝ) : Param :=
  (ω, 2 * √β * γ ω)

@[simp] theorem spectralParam_zero (β ω : ℝ) : spectralParam β (fun _ => 0) ω = (ω,0) := by
  simp [spectralParam]

/-- Recentring at a point of the chosen Borel cell doubles the
original frequency radius. The damping part has the same bound. -/
theorem spectral_close {γ : ℝ → ℝ} {β b ω ω' c : ℝ}
    (hβ : β ≤ 1) (hω : |ω-c| ≤ b) (hω' : |ω'-c| ≤ b)
    (hγ : |γ ω - γ ω'| ≤ b) :
    ‖spectralParam β γ ω - spectralParam β γ ω'‖ ≤ 2*b := by
  rw [Prod.norm_def]
  simp only [spectralParam, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  apply max_le
  · have h := abs_sub_le ω c ω'
    rw [abs_sub_comm c ω'] at h
    linarith
  · rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*√β)]
    have hh := sqrt_le_sqrt hβ
    rw [sqrt_one] at hh
    exact mul_le_mul (by linarith) hγ (abs_nonneg _) zero_le_two

/-- The path parameter is (D, D c(Dt)). -/
def generator (h : Pair) : Family Pair :=
  let L : Param →ₗ[ℝ] Pair →L[ℝ] Pair := {
    toFun := fun p => Damping.Clusters.generator 1 p h
    map_add' := by
      intro p q
      apply ContinuousLinearMap.ext
      intro z
      change Damping.Clusters.generator 1 (p+q) h z =
        Damping.Clusters.generator 1 p h z + Damping.Clusters.generator 1 q h z
      simp only [Damping.Clusters.generator_apply]
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
    map_smul' := by
      intro t p
      apply ContinuousLinearMap.ext
      intro z
      change Damping.Clusters.generator 1 (t • p) h z = t • Damping.Clusters.generator 1 p h z
      simp only [Damping.Clusters.generator_apply]
      apply Prod.ext <;> simp [smul_eq_mul] <;> ring }
  L.mkContinuous (2*‖h‖) (fun p => (Damping.Clusters.generator_norm zero_le_one p h).trans_eq
    (by ring))

theorem generator_apply (h : Pair) (p : Param) :
    generator h p = Damping.Clusters.generator 1 p h := rfl

theorem generator_bound (h : Pair) : ‖generator h‖ ≤ 2*‖h‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro p
  exact (Damping.Clusters.generator_norm zero_le_one p h).trans_eq (by ring)

theorem generator_sub_bound (h k : Pair) : ‖generator h - generator k‖ ≤ 2*‖h-k‖ := by
  have he : generator h - generator k = generator (h-k) :=
    ContinuousLinearMap.ext fun p => Damping.Clusters.generator_sub_right 1 p h k
  rw [he]
  exact generator_bound _

theorem continuous_generator : Continuous generator := by
  have hl : LipschitzWith 2 generator := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro h k
    simpa using generator_sub_bound h k
  exact hl.continuous

/-- The coefficient on each normalized interval, with the physical
frequency and damping kept as arguments. -/
def packed (ρ D : ℕ → ℝ) (c : ℕ → ℝ → ℝ) : Kernel Pair :=
  fun i t => generator (ρ i • (D i, D i * c i (D i * t)))

variable {ρ D F : ℕ → ℝ} {c d : ℕ → ℝ → ℝ} {B : ℝ} {ω : Param} {n : ℕ}

theorem scaled_mem {t D : ℝ} (hD : 0 ≤ D) (ht : t ∈ Icc (0:ℝ) 1) :
    D * t ∈ Icc (0:ℝ) D :=
  ⟨mul_nonneg hD ht.1, mul_le_of_le_one_right hD ht.2⟩

theorem packed_regular (ρ : ℕ → ℝ) (hD : ∀ i, 0 ≤ D i)
    (hc : ∀ i, ContinuousOn (c i) (Icc 0 (D i))) : Regular (packed ρ D c) := by
  intro i
  have hm : MapsTo (fun t => D i * t) (Icc (0:ℝ) 1) (Icc 0 (D i)) :=
    fun _ ht => scaled_mem (hD i) ht
  have hct : ContinuousOn (fun t => c i (D i * t)) (Icc 0 1) :=
    (hc i).comp (continuous_const.mul continuous_id).continuousOn hm
  have hh : ContinuousOn (fun t => (D i, D i * c i (D i * t))) (Icc 0 1) :=
    continuousOn_const.prodMk (continuousOn_const.mul hct)
  exact continuous_generator.comp_continuousOn (hh.const_smul (ρ i))

theorem packed_apply (ρ D : ℕ → ℝ) (c : ℕ → ℝ → ℝ) (i : ℕ)
    (t : ℝ) (p : Param) (z : Pair) :
    packed ρ D c i t p z =
      (D i * (p.1 * ρ i * z.2),
       D i * (-(p.1 * ρ i) * c i (D i * t) * z.1 - p.2 * ρ i * z.2)) := by
  change Damping.Clusters.generator 1 p (ρ i • (D i, D i * c i (D i * t))) z = _
  rw [Damping.Clusters.generator_apply]
  ext <;> simp [smul_eq_mul] <;> ring

theorem packed_physical (ρ D : ℕ → ℝ) (c : ℕ → ℝ → ℝ) (i : ℕ)
    (t ω β : ℝ) (γ : ℝ → ℝ) (z : Pair) :
    packed ρ D c i t (spectralParam β γ ω) z =
      (D i * (ω * ρ i * z.2),
       D i * (-(ω * ρ i) * c i (D i * t) * z.1 - 2 * √β * γ ω * ρ i * z.2)) :=
  packed_apply ρ D c i t (spectralParam β γ ω) z

theorem packed_controls (hB : 1 ≤ B) (hρ : ∀ i < n, 0 ≤ ρ i)
    (hD : ∀ i < n, 0 ≤ D i ∧ D i ≤ B)
    (hc : ∀ i < n, ∀ t ∈ Icc 0 (D i), |c i t| ≤ B) :
    Controls n (packed ρ D c) (fun i => 2 * B^2 * ρ i) := by
  intro i hi t ht
  obtain ⟨hD0, hDB⟩ := hD i hi
  have hg := hc i hi _ (scaled_mem hD0 (Ico_subset_Icc_self ht))
  have hb : ‖((D i, D i * c i (D i * t)) : Pair)‖ ≤ B^2 := by
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hD0, sq]
    exact max_le (hDB.trans (le_mul_of_one_le_right (hD0.trans hDB) hB))
      (mul_le_mul hDB hg (abs_nonneg _) (hD0.trans hDB))
  refine (generator_bound _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ i hi)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (hρ i hi)) zero_le_two).trans_eq
    (by ring)

/-- The phase estimate includes the change in duration. -/
theorem packed_local {i : ℕ} {q : ℝ} (hB : 1 ≤ B) (hρ : 0 ≤ ρ i)
    (hD : 0 ≤ D i ∧ D i ≤ B) (hF : 0 ≤ F i)
    (hd : ∀ t ∈ Icc 0 (F i), |d i t| ≤ B)
    (hcomp : ∀ t ∈ Ico (0:ℝ) 1,
      |D i - F i| + |c i (D i*t) - d i (F i*t)| ≤ q) :
    ∀ t ∈ Ico (0:ℝ) 1, ‖(packed ρ D c - packed ρ F d) i t‖ ≤ 4 * B * ρ i * q := by
  intro t ht
  have h := hcomp t ht
  have h1 := (le_add_of_nonneg_right (abs_nonneg _)).trans h
  have h2 := (le_add_of_nonneg_left (abs_nonneg _)).trans h
  have h3 := Damping.Clusters.phase_change hB
    (show |D i| ≤ B by rw [abs_of_nonneg hD.1]; exact hD.2)
    (hd _ (scaled_mem hF (Ico_subset_Icc_self ht))) h1 h2
  rw [Pi.sub_apply, Pi.sub_apply, packed, packed]
  refine (generator_sub_bound _ _).trans ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hρ) zero_le_two).trans_eq
    (by ring)

/-- A physical solution, sampled in scaled arc time, gives the actual
solution trace in the normalized variables. -/
theorem solves_packed {Y : Trace Pair} {z : Pair}
    (hD : ∀ i < n, 0 < D i) (h0 : Y 0 0 = z)
    (hjoin : ∀ i < n, Y (i+1) 0 = Y i (D i))
    (hy : ∀ i < n, ContinuousOn (Y i) (Icc 0 (D i)))
    (hode : ∀ i < n, ∀ s ∈ Ico 0 (D i), HasDerivWithinAt (Y i)
      (ω.1 * ρ i * (Y i s).2,
       -(ω.1 * ρ i) * c i s * (Y i s).1 - ω.2 * ρ i * (Y i s).2) (Ici s) s) :
    Solves n (packed ρ D c) ω z (fun i t => Y i (D i * t)) where
  cont i hi := (hy i hi).comp (continuous_const.mul continuous_id).continuousOn
    (fun _ ht => scaled_mem (hD i hi).le ht)
  join i hi := by simpa only [mul_zero, mul_one] using hjoin i hi
  init := by simpa only [mul_zero] using h0
  ode i hi t ht := by
    have hs : D i * t ∈ Ico 0 (D i) := ⟨mul_nonneg (hD i hi).le ht.1,
      mul_lt_of_lt_one_right (hD i hi) ht.2⟩
    have hd : HasDerivAt (fun s => D i * s) (D i) t := by
      simpa using (hasDerivAt_id' t).const_mul (D i)
    rw [packed_apply]
    exact (hode i hi _ hs).scomp t hd.hasDerivWithinAt
      (fun _ hu => mul_le_mul_of_nonneg_left hu (hD i hi).le)

end Kirchhoff.Weights.Cluster
