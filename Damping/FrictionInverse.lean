module

public import Damping.FrictionClassical
public import Damping.FrictionRealization

@[expose] public section

/-!
# Inverting the time and velocity transformation

A hypothetical strong trace of the rescaled path produces one of the
original path. This argument uses only the two energy coordinates and
works independently of the particular mechanism of blow-up.
-/

noncomputable section
open Set Filter Kirchhoff
open scoped Topology

namespace Damping.Friction

open Damping.String

variable {k ε T : ℝ} {w W : ℝ → ℝ → ℝ} {u v : ℝ → ℕ → ℝ} {u₀ v₀ : ℕ → ℝ}

theorem wave_posAt (k : ℝ) (u : ℝ → ℕ → ℝ) (t : ℝ) :
    wave (posAt k u) t = wave u (k*t) := rfl

theorem wave_velAt (k : ℝ) (v : ℝ → ℕ → ℝ) (t x : ℝ) :
    wave (velAt k v) t x = k * wave v (k*t) x := by
  unfold wave sineSeries
  rw [← tsum_mul_left]
  exact tsum_congr fun n => mul_assoc k (v (k*t) (n+1)) (sine n x)

theorem no_trace_change_time (hk : 0 < k) (hT : 0 < T)
    (h : ∀ t ∈ Ico 0 T, InDomain (1/2) (w t) ∧ InDomain 0 (velocity w t))
    (H : ∀ t ∈ Ico 0 (T/k), InDomain (1/2) (W t) ∧ InDomain 0 (velocity W t))
    (hx : ∀ t ∈ Ico 0 (T/k), W t = w (k*t))
    (hv : ∀ t ∈ Ico 0 (T/k), ∀ n, Kirchhoff.coeff (velocity W t) n =
      k * Kirchhoff.coeff (velocity w (k*t)) n)
    (hn : NoStrongTrace w T) : NoStrongTrace W (T/k) := by
  have hin : Tendsto (fun t => k⁻¹*t) (𝓝[<] T) (𝓝[<] (T/k)) := by
    simpa only [div_inv_eq_mul, div_mul_cancel₀ _ hk.ne'] using
      tends_from_left (inv_pos.mpr hk) (T/k)
  rw [noStrongTrace_iff_lp (div_pos hT hk) H]
  intro p hp
  let F : EnergySeq × EnergySeq → EnergySeq × EnergySeq := fun z => (z.1,k⁻¹ • z.2)
  have hc : Continuous F :=
    continuous_fst.prodMk (continuous_snd.const_smul k⁻¹)
  apply (noStrongTrace_iff_lp hT h).mp hn (F p)
  refine ((hc.tendsto p).comp (hp.comp hin)).congr' ?_
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  have ht' : k⁻¹*t ∈ Ico 0 (T/k) :=
    ⟨mul_nonneg (inv_pos.mpr hk).le ht.1,
      (lt_div_iff₀' hk).mpr (by rw [mul_inv_cancel_left₀ hk.ne']; exact ht.2)⟩
  change F (energyPath W (T/k) H (k⁻¹*t)) = energyPath w T h t
  refine Prod.ext (lp.ext (funext fun n => ?_)) (lp.ext (funext fun n => ?_))
  · change (energyPath W _ H _).1 n = _
    rw [energyPath_fst H ht', energyPath_fst h ht, hx _ ht', mul_inv_cancel_left₀ hk.ne']
  · change k⁻¹ * (energyPath W _ H _).2 n = _
    rw [energyPath_snd H ht', energyPath_snd h ht, hv _ ht', mul_inv_cancel_left₀ hk.ne',
      inv_mul_cancel_left₀ hk.ne']

/-- In the rescaled wave the velocity at time zero, as at every later
time, is exactly the normalized velocity divided by √ε. -/
theorem velocity_change_time (he : 0 < ε)
    (hs : Solves (fun _ => delta ε) (Ico 0 T) u₀ v₀ u v)
    (hu : RapidOn T (positiveModes u)) (hv : RapidOn T (positiveModes v))
    {t : ℝ} (ht : t ∈ Ico 0 (Real.sqrt ε * T)) (x : ℝ) :
    velocity (wave (posAt (speed ε) u)) t x =
      speed ε * velocity (wave u) (speed ε * t) x := by
  have hk := speed_pos he
  have hp := to_physical he hs.2.2.start.2 hs
  rw [← scale_interval] at ht hp
  rw [hp.wave_velocity he (rapid_time hk hu) (rapid_velocity hk hv) ht,
    hs.velocity_eq hu hv (maps_interval hk T ht), wave_velAt]

theorem transfer_no_trace (he : 0 < ε)
    (hs : Solves (fun _ => delta ε) (Ico 0 T) u₀ v₀ u v)
    (hu : RapidOn T (positiveModes u)) (hv : RapidOn T (positiveModes v))
    (hn : NoStrongTrace (wave u) T) :
    NoStrongTrace (wave (posAt (speed ε) u)) (Real.sqrt ε * T) := by
  have hk := speed_pos he
  have hp := to_physical he hs.2.2.start.2 hs
  rw [← scale_interval] at hp ⊢
  have hu' := rapid_time hk hu
  have hv' := rapid_velocity hk hv
  refine no_trace_change_time hk hs.2.2.start.2
    (fun _ ht => ⟨(hs.all_domains hu hv ht _).1, (hs.all_domains hu hv ht _).2⟩)
    (fun _ ht => ⟨(hp.wave_domains he hu' hv' ht _).1,(hp.wave_domains he hu' hv' ht _).2⟩)
    (fun _ _ => rfl) ?_ hn
  intro t ht n
  rw [hp.wave_velocity he hu' hv' ht, hs.velocity_eq hu hv (maps_interval hk T ht),
    coeff_wave hv' ht, coeff_wave hv (maps_interval hk T ht)]
  rfl

end Damping.Friction
