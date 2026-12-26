module

public import Damping.SineTrace
public import Damping.SineEnergy
public import Damping.EnergyImproper

@[expose] public section

/-!
# Physical loss up to the terminal time

An escaping energy packet retained all the way up to T gives a positive
lower bound for the terminal scalar energy. This does not assert an
energy-space limit of the solution itself.
-/

noncomputable section
open Set Filter MeasureTheory Kirchhoff
open scoped Topology

namespace Damping.String

variable {u v : ℝ → ℕ → ℝ} {u₀ v₀ : ℕ → ℝ} {γ : ℝ → ℝ} {T t G c : ℝ}

theorem power_nonneg (hγ : ∀ n, 0 ≤ γ (freq n)) (w : ℝ → ℝ → ℝ) (r : ℝ) :
    0 ≤ power γ w r :=
  tsum_nonneg fun n => mul_nonneg (hγ n) (sq_nonneg _)

theorem Solves.lifetime_balance (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) :
    IntegrableOn (power γ (wave u)) (Ico 0 T) ∧
      Tendsto (doubledEnergy (wave u)) (𝓝[<] T)
        (𝓝 (doubledEnergy (wave u) 0 - 4 * ∫ s in Ico 0 T, power γ (wave u) s)) := by
  let P := power γ (wave u)
  have hT : 0 < T := hs.2.2.start.2
  have hbound (r : ℝ) (hr : r ∈ Ico 0 T) (_ : 0 ≤ r) :
      IntervalIntegrable P volume 0 r ∧ (∫ s in (0 : ℝ)..r, P s) ≤ doubledEnergy (wave u) 0 / 4 := by
    obtain ⟨hi, he⟩ := hs.energy_balance ha hb hG hg hr
    have hp : 0 ≤ doubledEnergy (wave u) r := by
      rw [hs.energy_eq_modal ha hb hr]
      unfold modalEnergy modalStrain
      exact add_nonneg (add_nonneg (tsum_nonneg fun _ => sq_nonneg _)
        (mul_nonneg zero_le_one (tsum_nonneg fun _ => sq_nonneg _))) (by positivity)
    exact ⟨hi, by unfold P; linarith only [he, hp]⟩
  have hi : IntegrableOn P (Ico 0 T) :=
    (Energy.integrableOn_forward ordConnected_Ico hs.2.2.start
      (power_nonneg hγ (wave u)) hbound).mono_set fun _ hr => ⟨hr, hr.1⟩
  have hI : IntegrableOn P (Icc 0 T) :=
    (integrableOn_Icc_iff_integrableOn_Ico (by finiteness)).2 hi
  have hsub : 𝓝[<] T ≤ 𝓝[Icc 0 T] T :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ico_mem_nhdsLT hT) Ico_subset_Icc_self))
  have hl : Tendsto (fun t => ∫ r in Icc 0 t, P r) (𝓝[<] T)
      (𝓝 (∫ r in Ico 0 T, P r)) := by
    rw [← integral_Icc_eq_integral_Ico]
    exact ((intervalIntegral.continuousOn_primitive_Icc hI) T
      (right_mem_Icc.mpr hT.le)).tendsto.mono_left hsub
  refine ⟨hi, (tendsto_const_nhds.sub (hl.const_mul 4)).congr' ?_⟩
  filter_upwards [Ico_mem_nhdsLT hT] with r hr
  change doubledEnergy (wave u) 0 - 4 * (∫ s in Icc 0 r, P s) = doubledEnergy (wave u) r
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.1]
  exact sub_eq_of_eq_add (hs.energy_balance ha hb hG hg hr).2.symm

theorem Solves.retained (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) (hc : 0 < c)
    (he : Escape.Escapes (𝓝[<] T) (fun s n => freq n * positiveModes u s n)
      (positiveModes v) c) :
    IntegrableOn (power γ (wave u)) (Ico 0 T) ∧
      (∃ E ≥ c, 0 < E ∧ Tendsto (doubledEnergy (wave u)) (𝓝[<] T) (𝓝 E) ∧
        E + 4 * (∫ s in Ico 0 T, power γ (wave u) s) = doubledEnergy (wave u) 0) ∧
      NoStrongTrace (wave u) T ∧ Blowup T u v := by
  obtain ⟨hi, hl⟩ := hs.lifetime_balance ha hb hG hg hγ
  refine ⟨hi, ?_, hs.terminal_of_escape ha hb hc he⟩
  have hT : 0 < T := hs.2.2.start.2
  have hlow : ∀ᶠ t in 𝓝[<] T, c ≤ doubledEnergy (wave u) t := by
    filter_upwards [Ico_mem_nhdsLT hT, he 1] with r hr hp
    obtain ⟨F, -, hF⟩ := hp
    have hx := ha.mul_freq.square.summable hr
    have hv := hb.square.summable hr
    have hsquare := hF.trans ((hx.add hv).sum_le_tsum F
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
    rw [hx.tsum_add hv] at hsquare
    rw [hs.energy_eq_modal ha hb hr, modalEnergy, one_mul]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [add_comm]
    exact hsquare
  have hlimit := ge_of_tendsto hl hlow
  exact ⟨_, hlimit, hc.trans_le hlimit, hl, sub_add_cancel _ _⟩

end Damping.String
