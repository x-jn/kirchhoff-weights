module

public import Damping.SpectralPrefix
public import Unified.StageDamping
public import Weights.ClusterInitial

@[expose] public section

/-!
# Spectral estimates for a finite chain

The active weights are one. At every other label we use its own
generation scale, independently of the current edge. Frequency and
damping bounds for the integral equation are imposed only on the law
of the packet. The bound for the centre applies to every possible
choice inside the cell.
-/

noncomputable section
namespace Damping.Clusters.Narrow

open MeasureTheory Set Filter Kirchhoff.Cascade Kirchhoff.Weights.Cluster
open Damping.Waits (freq ups cutoff le_freq one_le_freq scaled_damping_le)
open Kirchhoff.Unified

variable {a R α C M H β T ρ : ℝ} {S W : ℕ → ℝ} {k : ℕ}

def edgeWeight (R a : ℝ) (m : ℕ) (i : Label) : ℝ :=
  if i ∈ activeAt m then 1 else freq R a i.1

theorem edgeWeight_active {m : ℕ} {i : Label} (hi : i ∈ activeAt m) :
    edgeWeight R a m i = 1 := ite_eq_left hi

theorem edgeWeight_le (hR : 1 ≤ R) (ha : 1 ≤ a) (m : ℕ) (i : Label) :
    1 ≤ edgeWeight R a m i ∧ edgeWeight R a m i ≤ freq R a i.1 := by
  unfold edgeWeight
  split <;> simp only [one_le_freq hR ha, le_refl, and_self]

theorem wide (hR : 1 ≤ R) (ha : 1 ≤ a) (hC : 14*C ≤ R) (i : Label) :
    14*C ≤ freq R a i.1 :=
  hC.trans (le_freq (zero_le_one.trans hR) ha _)

theorem tolerance_le_cutoff {V : ℕ → ℝ} (hs : Stage.Ready a R α V S W k)
    (hα : α ≤ R) (i : Label) :
    tolerance (freq R a i.1) ≤ cutoff α S i.1 := by
  rw [tolerance,cutoff,Real.exp_le_exp]
  have hr := hα.trans (le_freq hs.rpos.le hs.growth.le i.1)
  have h := (hs.upper i.1).trans (hs.long_le hs.small i.1)
  have ht := mul_le_mul hr h (zero_le_one.trans (hs.Sle i.1))
    (hs.alpha.le.trans hr)
  nlinarith only [ht,sq_nonneg (freq R a i.1)]

variable {Y V : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ} {c r d : Label → ℝ}

section Window

variable (F : Narrow Label U ω γ c r)
  (hβ : β ≤ 1) (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))

include F hd in
theorem reference_near {Ω : Label → ℝ} (hc : ∀ i, |c i - R * Ω i| ≤ C) (i : Label) :
    |d i - R * Ω i| ≤ C + 1 := by
  have he : |d i - c i| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith only [(F.window_lo i).trans (hd i).1],
      by linarith only [(hd i).2.trans (F.window_hi i)]⟩
  exact (abs_sub_le _ (c i) _).trans ((add_le_add he (hc i)).trans_eq (add_comm _ _))

include F hd in
theorem reference_bounds (i : Label) {u : ℝ} (hi : F.windows.hi i ≤ u) :
    1 ≤ d i ∧ d i ≤ u ∧ 0 ≤ γ (d i) ∧ γ (d i) ≤ γ u := by
  have hlo := (F.windows.positive i).trans (hd i).1
  have hu := (hd i).2.trans hi
  have hv := zero_le_one.trans hlo
  exact ⟨hlo,hu,F.regular.2.1 _ hv,F.regular.1 hv (hv.trans hu) hu⟩

theorem frequency_ae (i : Label) :
    ∀ᵐ q ∂F.windows.law (F.curve hβ hd) i, |q.val.1| ≤ F.windows.hi i := by
  apply (ae_map_iff (F.curve hβ hd i).continuous.measurable.aemeasurable
    (measurableSet_le continuous_subtypeVal.fst.abs.measurable measurable_const)).mpr
  apply Eventually.of_forall
  intro x
  change |x.val| ≤ F.windows.hi i
  rw [abs_of_nonneg ((zero_le_one.trans (F.windows.positive i)).trans x.property.1)]
  exact x.property.2

theorem damping_le_ae (i : Label) {u : ℝ} (hi : F.windows.hi i ≤ u) :
    ∀ᵐ q ∂F.windows.law (F.curve hβ hd) i, q.val.2 ≤ 2 * γ u := by
  apply (ae_map_iff (F.curve hβ hd i).continuous.measurable.aemeasurable
    (measurableSet_le continuous_subtypeVal.snd.measurable measurable_const)).mpr
  apply Eventually.of_forall
  intro x
  have hx := (zero_le_one.trans (F.windows.positive i)).trans x.property.1
  have hu := x.property.2.trans hi
  have hr : Real.sqrt β ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hβ
  change 2 * Real.sqrt β * γ x.val ≤ 2 * γ u
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (F.regular.2.1 _ hx) hr).trans
      (F.regular.1 hx (hx.trans hu) hu)) zero_le_two

end Window

variable (F : Narrow Label U ω γ c (fun i => freq R a i.1))
  (hβ : β ≤ 1) (hd : ∀ i, d i ∈ phaseWindow γ (c i) (freq R a i.1))

include F hβ hd in
theorem parameter_bound (hs : Stage.Ready a R α (ups γ R a M) S W k)
    (hM : 1 ≤ M) (hC : M+4 ≤ C)
    (hcap : ∀ i, F.windows.hi i ≤ M * freq R a i.1) (i : Label) :
    ‖spectralParam β γ (d i)‖ + 2 ≤ C * freq R a i.1 := by
  obtain ⟨hlo,hi,hγ,hgu⟩ := F.reference_bounds hd i (hcap i)
  have h₁ := one_le_freq hs.scale hs.growth.le i.1
  have h₂ := (scaled_damping_le (U := ups γ R a M) (l := i.1) (ω := d i) hβ hγ
    (add_le_add le_rfl hgu)).trans (hs.U_le_freq i.1)
  have h₃ := mul_le_mul_of_nonneg_right hC (zero_le_one.trans h₁)
  rw [Prod.norm_def]
  simp only [spectralParam,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hlo),
    abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg β)) hγ)]
  rw [← le_sub_iff_add_le]
  apply max_le
  · linarith only [hi,h₁,h₃]
  nlinarith only [h₂,h₃,h₁,mul_le_mul_of_nonneg_right hM (zero_le_one.trans h₁)]

theorem edgeProfile (hR : 1 ≤ R) (ha : 1 ≤ a) (hMR : M ≤ R)
    (hH : 1 ≤ H) (hMH : M ≤ H) (hT : 0 ≤ T) (hβ₀ : 0 < β) (hHβ : 1 ≤ H*β)
    (hcap : ∀ i, F.windows.hi i ≤ M * freq R a i.1)
    (hact : ∀ m i, i ∈ activeAt m → F.windows.hi i ≤ M * freq R a (m/4))
    (I : Finset Label) (m : ℕ) :
    Profile (F.truncatedLaw hβ hd I) β H T (excess (fun j => edgeWeight R a m j.val))
      (phase (centres β γ d I) (fun i => freq R a i.val.1) (freq R a (m/4))⁻¹) := by
  have hf := one_le_freq hR ha (m/4)
  have hp := zero_lt_one.trans_le hf
  refine ⟨hH,hT,hβ₀,hβ.trans hH,hHβ,excess_nonneg
    (fun j => (edgeWeight_le hR ha m j.val).1),?_,
    F.dissipative_truncated hβ hd I (inv_pos.mpr hp).le⟩
  intro j
  filter_upwards [F.frequency_ae hβ hd j.val] with q hq
  change |q.val.1 * (freq R a (m/4))⁻¹| ≤ H + (edgeWeight R a m j.val ^ 2 - 1)
  rw [abs_mul,abs_of_nonneg (inv_pos.mpr hp).le,← div_eq_mul_inv]
  by_cases hj : j.val ∈ activeAt m
  · rw [edgeWeight_active hj,one_pow,sub_self,add_zero,div_le_iff₀ hp]
    exact hq.trans ((hact m _ hj).trans (mul_le_mul_of_nonneg_right hMH hp.le))
  rw [edgeWeight,ite_eq_right hj]
  have hr := one_le_freq hR ha j.val.1
  have hv : |q.val.1| / freq R a (m/4) ≤ freq R a j.val.1 := by
    rw [div_le_iff₀ hp,mul_comm]
    exact hq.trans ((hcap _).trans (mul_le_mul_of_nonneg_right
      (hMR.trans (le_freq (zero_le_one.trans hR) ha _)) (zero_le_one.trans hr)))
  nlinarith only [hv,hH,hr]

end Damping.Clusters.Narrow
