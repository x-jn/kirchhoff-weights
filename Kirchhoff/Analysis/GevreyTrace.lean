module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic.Positivity
public import Kirchhoff.Analysis.TerminalBlowup
public import Kirchhoff.Gevrey.Statement

@[expose] public section

/-!
# Weighted spectral energy of the extracted wave

The two active slots may depend on time. At any fixed time the exceptional packet
is finite. The same summable passive majorant controls every other frequency.
-/

noncomputable section

namespace Kirchhoff.Terminal.Approximation

open Set Filter
open scoped Topology

/-- A finite exceptional packet is harmless for every spectral weight. The two
constant denominators may be different, as in the normalization of the string. -/
theorem weighted_outside_packet {A W x v : ℕ → ℝ} (F : Finset ℕ) (c d : ℝ)
    (hW : ∀ n, 0 ≤ W n) (h : Summable (fun n => W n * A n ^ 2))
    (hp : ∀ n ∉ F, |x n| ≤ A n ∧ |v n| ≤ A n) :
    Summable (fun n => W n * ((x n / c) ^ 2 + (v n / d) ^ 2)) := by
  refine Summable.of_norm_bounded_eventually ((h.div_const (c^2)).add (h.div_const (d^2))) ?_
  filter_upwards [F.eventually_cofinite_notMem] with n hn
  obtain ⟨hx,hv⟩ := hp n hn
  have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hv' := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at hx' hv'
  have h₀ := hW n
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_pow, div_pow, mul_add,
    ← mul_div_assoc, ← mul_div_assoc]
  exact add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx' h₀) (sq_nonneg _))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv' h₀) (sq_nonneg _))

variable {β E : ℝ} {P : Approximation β E} {w : P.Extraction}

/-- The same weight is admissible at every fixed time on the physical interval.
There is no assertion that the weighted norm stays bounded as time approaches
the endpoint. -/
theorem Witness.weighted_series {W : ℕ → ℝ} (hw : Witness w)
    (hW : ∀ n, 0 ≤ W n) (h : Summable (fun n => W n * P.A n ^ 2))
    {t : ℝ} (ht : t ∈ Ico 0 w.endTime) :
    Summable (fun n => W n * (freq n ^ 2 * coeff (w.wave t) n ^ 2 +
      coeff (velocity w.wave t) n ^ 2)) := by
  have hp := hw.passive _ (Rescale.time_mem hw.coeff_pos ht)
  refine (weighted_outside_packet _ (√(β - w.B)) (β - w.B) hW h hp).congr ?_
  intro n
  rw [← mul_pow, Extraction.wave, hw.wave_modes.coeff_x ht, hw.wave_modes.coeff_v ht]
  rfl

/-- Every fixed frequency eventually leaves the moving packet, so a weak
terminal trace with the indicated Fourier limits obeys the same spectral
weight as the data. -/
theorem Witness.weighted_trace {W : ℕ → ℝ} (hw : Witness w)
    (hW : ∀ n, 0 ≤ W n) (h : Summable (fun n => W n * P.A n ^ 2))
    {f g : ℝ → ℝ}
    (hm : ∀ n, Tendsto (fun t => freq n * coeff (w.wave t) n) (𝓝[<] w.endTime)
         (𝓝 (freq n * coeff f n)) ∧
       Tendsto (fun t => coeff (velocity w.wave t) n) (𝓝[<] w.endTime)
         (𝓝 (coeff g n))) :
    Summable (fun n => W n * (freq n ^ 2 * coeff f n ^ 2 + coeff g n ^ 2)) := by
  obtain ⟨p, q, _, _, hx, hv, _, _⟩ := w.endpoints hw.pos
  have hp (n : ℕ) (_ : n ∉ (∅ : Finset ℕ)) : |p n| ≤ P.A n ∧ |q n| ≤ P.A n := by
    have hj := Duration.tendsto_generation w.duration_pos w.sum
    have he : ∀ᶠ t in 𝓝[<] w.T, |w.x t n| ≤ P.A n ∧ |w.v t n| ≤ P.A n := by
      filter_upwards [Ico_mem_nhdsLT hw.pos, hj.eventually (P.packet_above (freq n + 1))]
        with t ht ha
      exact hw.passive t ht n fun hn => (lt_add_one (freq n)).not_ge (ha n hn)
    exact ⟨le_of_tendsto (hx n).abs (he.mono fun _ ht => ht.1),
      le_of_tendsto (hv n).abs (he.mono fun _ ht => ht.2)⟩
  refine (weighted_outside_packet ∅ (√(β - w.B)) (β - w.B) hW h hp).congr ?_
  intro n
  have he : ∀ᶠ t in 𝓝[<] w.endTime, t ∈ Ico 0 w.endTime := Ico_mem_nhdsLT hw.wave_time_pos
  obtain ⟨hx', hv'⟩ := Rescale.limits hw.coeff_pos hx hv n
  have hf := tendsto_nhds_unique (hm n).1
    (hx'.congr' (he.mono fun _ ht => (hw.wave_modes.coeff_x ht n).symm))
  have hg := tendsto_nhds_unique (hm n).2
    (hv'.congr' (he.mono fun _ ht => (hw.wave_modes.coeff_v ht n).symm))
  rw [← mul_pow, hf, hg]

/-- A summable exponential square majorant gives Gevrey data on the same
extraction that supplies the maximal lifespan and the energy defect. -/
theorem Witness.gevrey {s r : ℝ} (hw : Witness w)
    (h : Summable (fun n => Real.exp (2*r*freq n ^ (1/s:ℝ)) * P.A n ^ 2)) :
    GevreyData s r (w.wave 0) w.initVelocity := by
  have h₀ : (0 : ℝ) ∈ Ico 0 w.endTime := ⟨le_rfl, hw.wave_time_pos⟩
  have hv : velocity w.wave 0 = w.initVelocity := hw.wave_modes.velocity_eq h₀
  rw [← hv]
  exact hw.weighted_series (W := fun n => Real.exp (2*r*freq n ^ (1/s:ℝ)))
    (fun _ => (Real.exp_pos _).le) h h₀

/-- The Gevrey radius works at every preterminal time. -/
theorem Witness.gevrey_at {s r : ℝ} (hw : Witness w)
    (h : Summable (fun n => Real.exp (2*r*freq n ^ (1/s:ℝ)) * P.A n ^ 2))
    {t : ℝ} (ht : t ∈ Ico 0 w.endTime) :
    GevreyData s r (w.wave t) (velocity w.wave t) :=
  hw.weighted_series (W := fun n => Real.exp (2*r*freq n ^ (1/s:ℝ)))
    (fun _ => (Real.exp_pos _).le) h ht

/-- The same radius also works for the weak terminal profiles. -/
theorem Witness.gevrey_trace {s r : ℝ} (hw : Witness w)
    (h : Summable (fun n => Real.exp (2*r*freq n ^ (1/s:ℝ)) * P.A n ^ 2))
    {f g : ℝ → ℝ}
    (hm : ∀ n, Tendsto (fun t => freq n * coeff (w.wave t) n) (𝓝[<] w.endTime)
         (𝓝 (freq n * coeff f n)) ∧
       Tendsto (fun t => coeff (velocity w.wave t) n) (𝓝[<] w.endTime)
         (𝓝 (coeff g n))) :
    GevreyData s r f g :=
  hw.weighted_trace (W := fun n => Real.exp (2*r*freq n ^ (1/s:ℝ)))
    (fun _ => (Real.exp_pos _).le) h hm

#print axioms Witness.gevrey
#print axioms Witness.gevrey_at
#print axioms Witness.gevrey_trace

end Kirchhoff.Terminal.Approximation
