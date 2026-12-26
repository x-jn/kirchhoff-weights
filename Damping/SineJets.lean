module

public import Damping.SineGrowth
public import Kirchhoff.PDE.Bootstrap
public import Kirchhoff.PDE.Spatial

@[expose] public section

/-!
# Time derivatives with spectral damping

We use the general sine series and time jet calculus in
`Kirchhoff.PDE.Bootstrap` and `Kirchhoff.PDE.Spatial` by Jianuo Xu.
The acceleration is proved for the damped equations directly.
The input series uses the positive index n+1, unlike the dummy-zero
indexing of the spectral solution.
-/

noncomputable section
open MeasureTheory Set Filter Kirchhoff Kirchhoff.TimeJet
open scoped Topology ContDiff

namespace Damping.String

variable {u v : ℝ → ℕ → ℝ} {u₀ v₀ : ℕ → ℝ} {γ : ℝ → ℝ} {T t τ : ℝ}

/-- Shift the physical frequencies to the indexing used in the series library. -/
def positiveModes (u : ℝ → ℕ → ℝ) (t : ℝ) (n : ℕ) := u t (n+1)

theorem freq_cast (n : ℕ) : (↑(n + 1 : ℕ) : ℝ) = freq n := by simp [freq]

theorem basis_succ (n : ℕ) (x : ℝ) : basis (n+1) x = sine n x := by
  simp only [basis, sine, freq_cast]

theorem Solves.rapid (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (hγ : ∀ n : ℕ, 0 ≤ γ n) (hu : SmoothData u₀) (hv : SmoothData v₀)
    (hc : ∀ τ ∈ Ico 0 T, ContinuousOn (stiffness u) (Icc 0 τ) ∧
      ∃ K, 0 ≤ K ∧ UpperSlope (stiffness u) τ K) :
    RapidOn T (positiveModes u) ∧ RapidOn T (positiveModes v) := by
  have H (τ : ℝ) (hτ : τ ∈ Ico 0 T) (k : ℕ) :
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ r ∈ Icc 0 τ, ∀ n : ℕ,
        (n : ℝ)^k * |(n : ℝ) * u r n| ≤ M n ∧ (n : ℝ)^k * |v r n| ≤ M n := by
    obtain ⟨hc', K, hK, hL⟩ := hc τ hτ
    exact hs.moment hγ hu hv hK hτ hc' hL k
  constructor
  · intro τ hτ k
    obtain ⟨M, hM, hb⟩ := H τ hτ k
    refine ⟨fun n => M (n+1), (summable_nat_add_iff 1).mpr hM, ?_⟩
    intro r hr n
    have h := (hb r hr (n+1)).1
    rw [freq_cast, abs_mul, abs_of_pos (freq_pos n)] at h
    have hf : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg n)
    exact le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) hf)
      (pow_nonneg (freq_pos n).le k)) h
  · intro τ hτ k
    obtain ⟨M, hM, hb⟩ := H τ hτ k
    refine ⟨fun n => M (n+1), (summable_nat_add_iff 1).mpr hM, ?_⟩
    intro r hr n
    simpa only [positiveModes, freq_cast] using (hb r hr (n+1)).2

/-- Count-measure strain agrees with the squared half-power in the shifted
coordinates. The summability proof precedes the integral-to-series step. -/
theorem stiffness_eq (hr : RapidOn T (positiveModes u)) (ht : t ∈ Ico 0 T) :
    stiffness u t = 1 + modalStrain (fun s n => freq n * positiveModes u s n) t := by
  let F (n : ℕ) := ‖(n : ℝ) • u t n‖ ^ 2
  have hs : Summable F := by
    apply (summable_nat_add_iff 1).mp
    simpa only [F, freq_cast, smul_eq_mul, Real.norm_eq_abs, sq_abs, positiveModes] using
      hr.mul_freq.square.summable ht
  have hi : Integrable F Measure.count := integrable_count_iff.mpr hs.norm
  have hz : F 0 = 0 := by simp [F]
  unfold stiffness Local.strain
  rw [integral_countable hi]
  have he : (fun n : ℕ => Measure.count.real {n} • F n) = F := by
    ext n
    simp [measureReal_def]
  rw [he, hs.tsum_eq_zero_add, hz, zero_add]
  simp only [modalStrain, F, Real.norm_eq_abs, smul_eq_mul, sq_abs, positiveModes, freq_cast]

/-- The linearly growing multiplier requires just one more moment. -/
theorem rapid_damping {f : ℝ → ℕ → ℝ} (hf : RapidOn T f)
    {G : ℝ} (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n) :
    RapidOn T (fun t n => γ (freq n) * f t n) := by
  intro τ hτ k
  obtain ⟨M, hm, hb⟩ := hf.mul_freq τ hτ k
  refine ⟨_, hm.mul_left G, ?_⟩
  intro r hr n
  have h := hb r hr n
  rw [abs_mul, abs_of_pos (freq_pos n)] at h
  rw [abs_mul]
  calc
    _ ≤ freq n ^ k * ((G * freq n) * |f r n|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg n) (abs_nonneg _))
        (pow_nonneg (freq_pos n).le k)
    _ = G * (freq n ^ k * (freq n * |f r n|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hG

theorem jet_damping {k : ℕ} {f : ℝ → ℕ → ℝ} (hf : Jet T k f)
    {G : ℝ} (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n) :
    Jet T k (fun t n => γ (freq n) * f t n) := by
  induction k generalizing f with
  | zero => exact rapid_damping hf hG hg
  | succ _ ih =>
    obtain ⟨hr, f', hd, hj⟩ := hf
    exact ⟨rapid_damping hr hG hg, _, fun t ht n => (hd t ht n).const_mul _, ih hj⟩

/-- The acceleration in normalized displacement and velocity coordinates. -/
def force (γ : ℝ → ℝ) (a b : ℝ → ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  -(freq n * (1 + modalStrain (fun s i => freq i * a s i) t)) * (freq n * a t n)
    - (2 * γ (freq n)) * b t n

theorem jet_force {k : ℕ} {a b : ℝ → ℕ → ℝ} (ha : Jet T k a) (hb : Jet T k b)
    {G : ℝ} (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n) :
    Jet T k (force γ a b) := by
  have hx := ha.mul_freq
  have hX := (hx.mul hx).tsum_mul hx
  have hA := (hx.add hX).mul_freq.const_mul (-1)
  have hB := (jet_damping hb hG hg).const_mul (-2)
  apply (hA.add hB).congr
  intro r _ n
  simp only [force, modalStrain, sq]
  ring

theorem Solves.eqns (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (hu : RapidOn T (positiveModes u)) :
    Derives T (positiveModes u) (positiveModes v) ∧
    Derives T (positiveModes v) (force γ (positiveModes u) (positiveModes v)) := by
  have mem (r : ℝ) (hr : r ∈ Ico 0 T) : Ico (0 : ℝ) T ∈ 𝓝[Ici 0] r := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr.2)]
      with s hs hst using ⟨hs, hst⟩
  constructor
  · intro r hr n
    exact ((hs.mode (n+1)).du r hr).mono_of_mem_nhdsWithin (mem r hr)
  · intro r hr n
    have he := ((hs.mode (n+1)).dv r hr).mono_of_mem_nhdsWithin (mem r hr)
    simpa only [stiffness_eq hu hr, freq_cast, positiveModes, force, smul_eq_mul] using he

/-- Induct over the differentiability order, keeping all polynomial moments. -/
theorem damped_jets {a b : ℝ → ℕ → ℝ} (ha : RapidOn T a) (hb : RapidOn T b)
    (hda : Derives T a b) (hdb : Derives T b (force γ a b))
    {G : ℝ} (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n) (k : ℕ) :
    Jet T k a ∧ Jet T k b := by
  induction k with
  | zero => exact ⟨ha, hb⟩
  | succ _ ih =>
    exact ⟨⟨ha, b, hda, ih.2⟩, ⟨hb, _, hdb, jet_force ih.1 ih.2 hG hg⟩⟩

end Damping.String
