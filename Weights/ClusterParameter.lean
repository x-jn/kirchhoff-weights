module

public import Damping.SpectralBounds
public import Weights.ClusterDistances

@[expose] public section

/-!
# Packet parameters on the actual spectral windows

The damping scale on an edge of generation n is U n / λ n. A passive
packet contributes one power of its own frequency scale. The estimate
uses the upper bound on the physical support and remains valid after
moving the marked point anywhere in its window.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Kirchhoff.Cascade Damping.Clusters Damping.Clusters.Narrow
open Damping.Waits (freq ups err one_le_freq)
open Kirchhoff.Unified.Stage (Ready)

variable {Y V : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 μ} {ω : Y → ℝ} {γ : ℝ → ℝ}
  {a R α β M H : ℝ} {S W : ℕ → ℝ} {k : ℕ} {c d : Label → ℝ}
  (F : Narrow Label U ω γ c (fun i => freq R a i.1))
  (hβ : β ≤ 1) (hd : ∀ i, d i ∈ phaseWindow γ (c i) (freq R a i.1))

theorem physical_parameter_scale (hs : Ready a R α (ups γ R a M) S W k)
    (hM : 1 ≤ M) (hMH : M ≤ H)
    (hcap : ∀ i, F.windows.hi i ≤ M * freq R a i.1)
    (hact : ∀ m i, i ∈ activeAt m → F.windows.hi i ≤ M * freq R a (m/4))
    (I : Finset Label) (m : ℕ) :
    ParameterScale (F.truncatedLaw hβ hd I) H (err (ups γ R a M) R a (m/4))
      (phase (centres β γ d I) (fun j => freq R a j.val.1) (freq R a (m/4))⁻¹)
      (fun j => edgeWeight R a m j.val) := by
  have hl := one_le_freq hs.scale hs.growth.le (m/4)
  have ht := zero_lt_one.trans_le hl
  have hu := hs.one (m/4)
  refine ⟨fun j => (edgeWeight_le hs.scale hs.growth.le m j.val).1,
    (hs.errpos _).le,?_,?_⟩
  · intro j
    filter_upwards [F.frequency_ae hβ hd j.val] with q hq
    change |q.val.1 * (freq R a (m/4))⁻¹| ≤ H * edgeWeight R a m j.val
    rw [abs_mul,abs_of_pos (inv_pos.mpr ht),← div_eq_mul_inv,div_le_iff₀ ht]
    by_cases hj : j.val ∈ activeAt m
    · rw [edgeWeight_active hj,mul_one]
      exact (hq.trans (hact m j.val hj)).trans (mul_le_mul_of_nonneg_right hMH ht.le)
    rw [edgeWeight,ite_eq_right hj]
    have hl' := zero_le_one.trans (one_le_freq hs.scale hs.growth.le j.val.1)
    exact (hq.trans (hcap j.val)).trans ((mul_le_mul_of_nonneg_right hMH hl').trans
      (le_mul_of_one_le_right (mul_nonneg ((zero_le_one.trans hM).trans hMH) hl') hl))
  intro j
  have hd' : ∀ᵐ q ∂F.truncatedLaw hβ hd I j,
      q.val.2 ≤ 2 * ups γ R a M (m/4) * edgeWeight R a m j.val := by
    by_cases hj : j.val ∈ activeAt m
    · filter_upwards [F.damping_le_ae hβ hd j.val (hact m j.val hj)] with q hq
      rw [edgeWeight_active hj,mul_one]
      exact hq.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) zero_le_two)
    filter_upwards [F.damping_le_ae hβ hd j.val (hcap j.val)] with q hq
    rw [edgeWeight,ite_eq_right hj,mul_assoc]
    have h1 : γ (M * freq R a j.val.1) ≤ freq R a j.val.1 :=
      (le_add_of_nonneg_left zero_le_one).trans (hs.U_le_freq j.val.1)
    exact hq.trans (mul_le_mul_of_nonneg_left
      (h1.trans (le_mul_of_one_le_left
        (zero_le_one.trans (one_le_freq hs.scale hs.growth.le _)) hu)) zero_le_two)
  filter_upwards [hd',F.damping_ae hβ hd j.val] with q hq hq'
  refine ⟨mul_nonneg hq' (inv_pos.mpr ht).le,?_⟩
  exact (mul_le_mul_of_nonneg_right hq (inv_pos.mpr ht).le).trans_eq (by
    rw [err,div_eq_mul_inv]
    ring)

end Kirchhoff.Weights.Cluster
