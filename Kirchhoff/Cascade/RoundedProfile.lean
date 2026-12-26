module

public import Kirchhoff.Cascade.FactorBox
public import Kirchhoff.Cascade.Frequencies

@[expose] public section

/-!
# Stability of the active frequency domain after rounding

Rounding a periodic family of factors need not give another periodic family.
For an individual edge only a finite prefix needs to be represented. A bound
valid for every period can be applied to that prefix, independently of the
total number of generations retained.
-/

noncomputable section

namespace Kirchhoff.Cascade.Factors.Profile

open Function Filter Metric Set Letter Real Frequencies
open scoped Topology

variable {a f g κ lo hi : ℝ} {R p : ℕ} [NeZero p]

/-- Edge data in the local time variable for any scaled frequency sequence. -/
def data (ν : ℕ → Label → ℝ) (m : ℕ) : EdgeData :=
  let pair (k : ℕ) := (ν (m/4) ((k+3)/4,F), ν (m/4) ((k+1)/4,G))
  (Fin.ofNat 4 m, pair m, pair (m+1))

/-- Restrict an arbitrary factor sequence to a period of length `q`. -/
def finiteView (q : ℕ) (z : Label → ℝ) : Values q := fun s => z (s.1.val,s.2)

/-- Only indices below `m + 2` are consulted on edge `m`. -/
theorem data_eq (a f g : ℝ) (z : Label → ℝ) (m : ℕ) :
    data (fun j i => (a^j)⁻¹ * (a ^ i.1 * base f g i.2 * z i)) m =
      edgeData a f g (finiteView (m+2) z) m := by
  have he (k : ℕ) (r : Letter) (hk : k < m + 2) :
      finiteView (m+2) z (Factors.slot (m+2) (k,r)) = z (k,r) := by
    simp only [finiteView, Factors.slot, Fin.val_ofNat, Nat.mod_eq_of_lt hk]
  simp only [data, edgeData, markPair, localFreq, Ω]
  rw [he ((m+3)/4) F (by omega), he ((m+1)/4) G (by omega),
    he ((m+1+3)/4) F (by omega), he ((m+1+1)/4) G (by omega)]

/-- Actual factors after dividing out the nominal unperturbed frequency. -/
def roundedFactor (R : ℕ) (a f g : ℝ) (b : Values p) (i : Label) : ℝ :=
  (ω R (Ω a f g b) i : ℝ) / (R * a ^ i.1 * base f g i.2)

theorem rounded_eq (ha : 0 < a) (hf : 0 < f) (hfg : f < g) {b : Values p}
    (h : Admissible R (Ω a f g b)) (m : ℕ) :
    data (ρ R (Ω a f g b) a) m =
      edgeData a f g (finiteView (m+2) (roundedFactor R a f g b)) m := by
  rw [← data_eq]
  apply congrArg (fun ν => data ν m)
  funext j i
  have hb := hf.trans_le (base_bounds hfg i.2).1
  have hR : 0 < (R : ℝ) := by exact_mod_cast h.pos
  simp only [ρ, roundedFactor]
  field_simp

/-- Adjacent edges still use exactly the same physical frequencies. -/
theorem shared_rounded (ha : 0 < a) {b : Values p}
    (h : Admissible R (Ω a f g b)) (m : ℕ) :
    (data (ρ R (Ω a f g b) a) m).2.2 =
      a ^ ((m+1)/4 - m/4) • (data (ρ R (Ω a f g b) a) (m+1)).2.1 := by
  have hR : 0 < (R : ℝ) := by exact_mod_cast h.pos
  have hs (i : Label) : ρ R (Ω a f g b) a (m/4) i =
      a ^ ((m+1)/4 - m/4) * ρ R (Ω a f g b) a ((m+1)/4) i := by
    rw [ρ, ρ, pow_sub₀ a ha.ne' (by omega : m / 4 ≤ (m + 1) / 4)]
    field_simp
  exact Prod.ext (hs _) (hs _)

/-- The minimum nominal frequency `f` suffices for every label. -/
theorem roundedFactor_dist (ha : 1 ≤ a) (hf : 0 < f) (hfg : f < g)
    {b : Values p} (h : Admissible R (Ω a f g b))
    {d : ℝ} (hd : 0 < d) (hR : 1 ≤ (R : ℝ) * (f * d)) (i : Label) :
    dist (roundedFactor R a f g b i) (b (Factors.slot p i)) ≤ d / 2 := by
  let c := (R : ℝ) * a ^ i.1 * base f g i.2
  have hr : 0 < (R : ℝ) := by exact_mod_cast h.pos
  have hl : (R : ℝ) * f ≤ c := mul_le_mul
    (le_mul_of_one_le_right hr.le (one_le_pow₀ ha)) (base_bounds hfg i.2).1 hf.le
    (mul_nonneg hr.le (pow_nonneg (zero_le_one.trans ha) i.1))
  have hc := (mul_pos hr hf).trans_le hl
  have hb : b (Factors.slot p i) = (R : ℝ) * Ω a f g b i / c := by
    apply (eq_div_iff hc.ne').mpr
    unfold c Ω
    ring
  rw [Real.dist_eq, roundedFactor]
  change |(ω R (Ω a f g b) i : ℝ) / c - _| ≤ _
  rw [hb, ← sub_div, abs_div, abs_of_pos hc]
  refine (div_le_iff₀ hc).mpr ((h.rounding i).trans ?_)
  linarith [mul_le_mul_of_nonneg_right hl hd.le]

omit [NeZero p] in
/-- Finitely many slots give a common margin inside the original open box. -/
theorem factors_margin {b : Values p} (hb : b ∈ box lo hi) :
    ∃ d : ℝ, 0 < d ∧ ∀ i : Fin p × Letter, ball (b i) d ⊆ Ioo lo hi := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, b i + t ∈ Ioo lo hi := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun t : ℝ => b i + t) := continuous_const.add continuous_id
    exact hc.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa using hb i))
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨d, hd, fun i x hx => ?_⟩
  have ht : x - b i ∈ ball (0 : ℝ) d := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hx
  simpa using hsub ht i

/-- The threshold depends on the selected factors. No finite cutoff is used. -/
theorem eventually_in_box (ha : 1 < a) (hf : 0 < f) (hfg : f < g)
    (hκ : 0 < κ) (hlo : 0 < lo) {b : Values p} (hb : b ∈ box lo hi)
    (hinj : Injective (Ω a f g b)) :
    ∀ᶠ J : ℕ in atTop, ∀ R : ℕ, exp (4 * κ * J) ≤ R →
      Admissible R (Ω a f g b) ∧ ∀ i, roundedFactor R a f g b i ∈ Ioo lo hi := by
  obtain ⟨d, hd, hsub⟩ := factors_margin hb
  obtain ⟨η, hη, hs⟩ := uniform_gap ha hf hfg hlo hb hinj
  have hA := eventually_admissible ha.le (mul_pos hf hlo) hη hκ
    (fun i => (Ω_bounds (zero_lt_one.trans ha) hf hfg hlo hb i).1) hs
  have hg : Tendsto (fun J : ℕ => exp (4 * κ * J)) atTop atTop :=
    tendsto_exp_atTop.comp (Tendsto.const_mul_atTop
      (by positivity : 0 < 4 * κ) tendsto_natCast_atTop_atTop)
  filter_upwards [hA, hg.eventually (eventually_ge_atTop (1 / (f*d)))] with J hJ hc
  intro R hR
  have h := hJ R hR
  have ht := (div_le_iff₀ (mul_pos hf hd)).mp (hc.trans hR)
  refine ⟨h, fun i => hsub (Factors.slot p i) (Metric.mem_ball.mpr ?_)⟩
  exact (roundedFactor_dist ha.le hf hfg h hd ht i).trans_lt (by linarith)
/-- Any common set for all periods still contains all actual rounded data.
The finite view used here varies with the edge. -/
theorem eventually_mem (ha : 1 < a) (hf : 0 < f) (hfg : f < g)
    (hκ : 0 < κ) (hlo : 0 < lo) {b : Values p} (hb : b ∈ box lo hi)
    (hinj : Injective (Ω a f g b)) {S : Set EdgeData}
    (hS : ∀ (q : ℕ) [NeZero q], ∀ c : Values q, c ∈ box lo hi →
      ∀ m, edgeData a f g c m ∈ S) :
    ∀ᶠ J : ℕ in atTop, ∀ R : ℕ, exp (4 * κ * J) ≤ R →
      Admissible R (Ω a f g b) ∧ ∀ m, data (ρ R (Ω a f g b) a) m ∈ S := by
  filter_upwards [eventually_in_box ha hf hfg hκ hlo hb hinj] with J hJ
  intro R hR
  obtain ⟨h, hr⟩ := hJ R hR
  refine ⟨h, fun m => ?_⟩
  rw [rounded_eq (zero_lt_one.trans ha) hf hfg h]
  exact hS _ _ (fun i => hr (i.1.val, i.2)) m

/-- One compact set determined solely by the nominal neighborhood suffices
for every ideal family and all sufficiently large rounded realizations. -/
theorem compact_rounded_of_preimage (ha : 1 < a) (hf : 0 < f) (hfg : f < g)
    {U : Set EdgeData} (hU : ∀ r : Fin 4, template a f g r ⁻¹' U ∈ 𝓝 (fun _ => 1)) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < 1 ∧ 1 < hi ∧ ∃ S : Set EdgeData, IsCompact S ∧ S ⊆ U ∧
      ∀ (p : ℕ) [NeZero p], ∀ b : Values p, b ∈ box lo hi →
        (∀ m, edgeData a f g b m ∈ S) ∧
        (Injective (Ω a f g b) → ∀ κ : ℝ, 0 < κ →
          ∀ᶠ J : ℕ in atTop, ∀ R : ℕ, exp (4 * κ * J) ≤ R →
            Admissible R (Ω a f g b) ∧ ∀ m, data (ρ R (Ω a f g b) a) m ∈ S) := by
  obtain ⟨lo, hi, hlo, hlt, hgt, S, hS, hsub, hu⟩ :=
    compact_box_of_preimage (zero_lt_one.trans ha) f g hU
  exact ⟨lo, hi, hlo, hlt, hgt, S, hS, hsub, fun p _ b hb =>
    ⟨hu p b hb, fun hinj _ hκ => eventually_mem ha hf hfg hκ hlo hb hinj hu⟩⟩

/-- In the supremum norm on the four active entries there is no accumulation
of the scalar rounding errors. -/
theorem data_dist {b : Values p} {ν : ℕ → Label → ℝ} {m : ℕ} {ε : ℝ}
    (h : ∀ i : Label, |ν (m/4) i - Ω a f g b i / a^(m/4)| ≤ ε) :
    dist (data ν m).2 (edgeData a f g b m).2 ≤ ε := by
  simp only [data, edgeData, markPair, localFreq, inv_mul_eq_div,
    Prod.dist_eq, Real.dist_eq, max_le_iff]
  exact ⟨⟨h _, h _⟩, h _, h _⟩

theorem data_delta (ha : 0 < a) (hκ : 0 < κ) (hk : κ = log a / 3)
    {b : Values p} (h : Admissible R (Ω a f g b)) {J : ℕ}
    (hR : exp (4 * κ * J) ≤ R) (m : ℕ) :
    dist (data (ρ R (Ω a f g b) a) m).2 (edgeData a f g b m).2 ≤
      exp (-(2 * κ * J)) / 2 * exp (-κ * (J + ((m/4 : ℕ) : ℝ))) ^ 2 :=
  data_dist (h.scaled_delta ha hκ hk hR (m/4))

/-- The scale of generation zero already suffices for unweighted convergence
uniformly over the whole infinite itinerary. -/
theorem eventually_data_dist (ha : 1 ≤ a) (hκ : 0 < κ) (f g : ℝ) (b : Values p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ R : ℕ, exp (4 * κ * J) ≤ R → Admissible R (Ω a f g b) →
      ∀ m, dist (data (ρ R (Ω a f g b) a) m).2 (edgeData a f g b m).2 < ε := by
  have hg : Tendsto (fun J : ℕ => exp (4 * κ * J)) atTop atTop :=
    tendsto_exp_atTop.comp (Tendsto.const_mul_atTop
      (by positivity : 0 < 4 * κ) tendsto_natCast_atTop_atTop)
  filter_upwards [hg.eventually (eventually_gt_atTop (1 / ε))] with J hJ
  intro R hR h m
  have hr : 0 < (R : ℝ) := (exp_pos _).trans_le hR
  have h1 : (R : ℝ) ≤ 2 * R * a ^ (m/4) :=
    (show (R : ℝ) ≤ 2 * R by linarith).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha))
  have hu := (hJ.trans_le hR).trans_le h1
  exact (data_dist (h.scaled_rounding (zero_lt_one.trans_le ha) (m/4))).trans_lt
    ((div_lt_iff₀ (hr.trans_le h1)).mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ hε).mp hu))

/-- A continuous output restricted to one of the four types is uniformly
continuous on the corresponding slice of compact normalized data. -/
theorem uniform_slice {A : Type*} [PseudoMetricSpace A] {S : Set EdgeData}
    (hS : IsCompact S) {P : EdgeData → A} (hP : ContinuousOn P S) (r : Fin 4) :
    UniformContinuousOn (fun v => P (r,v)) (Prod.mk r ⁻¹' S) := by
  have hc : Continuous (fun v : (ℝ × ℝ) × ℝ × ℝ => (r,v)) :=
    continuous_const.prodMk continuous_id
  have hs : IsCompact (Prod.mk r ⁻¹' S) :=
    (hS.image continuous_snd).of_isClosed_subset (hS.isClosed.preimage hc)
      (fun v hv => ⟨(r,v), hv, rfl⟩)
  exact hs.uniformContinuousOn_of_continuous (hP.comp hc.continuousOn (fun _ hv => hv))

/-- Every finite list of continuous observables on the compact domain remains
uniformly close to its ideal values, for all edges at the same time. -/
theorem eventually_profile {A σ : Type*} [PseudoMetricSpace A] [Finite σ]
    (ha : 1 < a) (hf : 0 < f) (hfg : f < g)
    (hκ : 0 < κ) (hlo : 0 < lo) {b : Values p} (hb : b ∈ box lo hi)
    (hinj : Injective (Ω a f g b)) {S : Set EdgeData} (hS : IsCompact S)
    (hbox : ∀ (q : ℕ) [NeZero q], ∀ c : Values q, c ∈ box lo hi →
      ∀ m, edgeData a f g c m ∈ S)
    {P : σ → EdgeData → A} (hP : ∀ s, ContinuousOn (P s) S)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ R : ℕ, exp (4 * κ * J) ≤ R → ∀ s m,
      dist (P s (data (ρ R (Ω a f g b) a) m)) (P s (edgeData a f g b m)) < ε := by
  have hmain : ∀ᶠ J : ℕ in atTop, ∀ (s : σ) (r : Fin 4) (R : ℕ),
      exp (4 * κ * J) ≤ R → ∀ m, Fin.ofNat 4 m = r →
      dist (P s (data (ρ R (Ω a f g b) a) m)) (P s (edgeData a f g b m)) < ε := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun r => ?_
    obtain ⟨d, hd, hdist⟩ :=
      Metric.uniformContinuousOn_iff.mp (uniform_slice hS (hP s) r) ε hε
    filter_upwards [eventually_data_dist ha.le hκ f g b hd,
      eventually_mem ha hf hfg hκ hlo hb hinj hbox] with J hJ hmem
    intro R hR m hr
    subst r
    obtain ⟨h, he⟩ := hmem R hR
    exact hdist (data (ρ R (Ω a f g b) a) m).2 (he m)
      (edgeData a f g b m).2 (hbox p b hb m) (hJ R hR h m)
  filter_upwards [hmain] with J hJ
  exact fun R hR s m => hJ s _ R hR m rfl

end Kirchhoff.Cascade.Factors.Profile
