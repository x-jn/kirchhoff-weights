module

public import Damping.SinePhysical

@[expose] public section

/-!
# Physical power norms and the full terminal limit

The spectral files index modes by natural numbers with a dummy slot 0.
Physical coefficients use the normalized basis indexed n ↦ n+1. This
module gives the exact identity between the two energy sums, including
the summability assertions on both sides. Escape is a separate hypothesis
when drawing conclusions in the energy topology.
-/

noncomputable section
open MeasureTheory Set Filter Kirchhoff
open scoped Topology

namespace Damping.String

variable {u v : ℝ → ℕ → ℝ} {u₀ v₀ : ℕ → ℝ} {γ φ : ℝ → ℝ} {T t b c G : ℝ}

theorem higherEnergy_of_velocity
    (hvel : ∀ t ∈ Ico 0 T, velocity (wave u) t = wave v t)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (ht : t ∈ Ico 0 T) (h : 0 < b) :
    Summable (higherTerm b (u t) (v t)) ∧
      normSq (1/2 + b) (wave u t) + normSq b (velocity (wave u) t) =
        HigherEnergy b (u t) (v t) := by
  rw [hvel t ht]
  have hd := wave_domain ha ht (1/2 + b)
  have hv := wave_domain hb ht b
  have hterm (n : ℕ) :
      freq n ^ (4*b) * ((freq n * coeff (wave u t) n)^2 +
          coeff (wave v t) n ^ 2) =
        higherTerm b (u t) (v t) (n+1) := by
    obtain ⟨h₁, h₂⟩ := And.intro (coeff_wave ha ht n) (coeff_wave hb ht n)
    rw [higherTerm, h₁, h₂, freq_cast]
  have hm : Summable (higherTerm b (u t) (v t)) :=
    (summable_nat_add_iff 1).mp ((summable_weightedEnergy hd hv).congr hterm)
  refine ⟨hm, ?_⟩
  have hz : higherTerm b (u t) (v t) 0 = 0 := by
    simp [higherTerm, Real.zero_rpow (show 4*b ≠ 0 by positivity)]
  rw [weightedEnergy_eq hd hv, HigherEnergy, hm.tsum_eq_zero_add, hz, zero_add]
  exact tsum_congr hterm

theorem blowup_iff_of_velocity (hT : 0 < T)
    (hvel : ∀ t ∈ Ico 0 T, velocity (wave u) t = wave v t)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v)) :
    Blowup T u v ↔ ∀ b : ℝ, 0 < b →
      Tendsto (fun t => normSq (1/2 + b) (wave u t) + normSq b (velocity (wave u) t))
        (𝓝[<] T) atTop := by
  have heq (b : ℝ) (h : 0 < b) :
      (fun t => normSq (1/2 + b) (wave u t) + normSq b (velocity (wave u) t)) =ᶠ[𝓝[<] T]
        (fun t => HigherEnergy b (u t) (v t)) := by
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    exact (higherEnergy_of_velocity hvel ha hb ht h).2
  exact ⟨fun h b h₀ => (h.2 b h₀).2.congr' (heq b h₀).symm,
    fun h => ⟨hT, fun b h₀ => ⟨fun _ ht => (higherEnergy_of_velocity hvel ha hb ht h₀).1,
      (h b h₀).congr' (heq b h₀)⟩⟩⟩

theorem Solves.higher_energy (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (ht : t ∈ Ico 0 T) (h : 0 < b) :
    Summable (higherTerm b (u t) (v t)) ∧
      normSq (1/2 + b) (wave u t) + normSq b (velocity (wave u) t) =
        HigherEnergy b (u t) (v t) :=
  higherEnergy_of_velocity (fun _ hr => hs.velocity_eq ha hb hr) ha hb ht h

theorem Solves.blowup_iff (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v)) :
    Blowup T u v ↔ ∀ b : ℝ, 0 < b →
      Tendsto (fun t => normSq (1/2 + b) (wave u t) + normSq b (velocity (wave u) t))
        (𝓝[<] T) atTop :=
  blowup_iff_of_velocity hs.2.2.start.2 (fun _ hr => hs.velocity_eq ha hb hr) ha hb

/-- As in the undamped construction, a fixed positive packet above each
cutoff, at every sufficiently late time, rules out a strong energy trace.
This uses no bound on the rate at which the cutoff is crossed. -/
theorem Solves.terminal_of_escape (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hc : 0 < c)
    (he : Escape.Escapes (𝓝[<] T) (fun s n => freq n * positiveModes u s n)
      (positiveModes v) c) :
    NoStrongTrace (wave u) T ∧ Blowup T u v := by
  have hT : 0 < T := hs.2.2.start.2
  have H := Escape.terminal (u := wave u) hT hc he
    (fun _ hr n => congrArg (freq n * ·) (hs.coefficients ha hb hr n).1)
    (fun _ hr n => (hs.coefficients ha hb hr n).2)
    (fun _ hr q _ => hs.all_domains ha hb hr q)
  exact ⟨H.1, (hs.blowup_iff ha hb).mpr H.2⟩

/-- Recover every weighted estimate on the same actual data, without
placing a condition on the extension of the weight below 1. -/
theorem Solves.initial_estimates (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hw : AllWeights φ u₀ v₀) :
    ∀ Θ q : ℝ, 0 < Θ → 0 < q → Summable (fun n =>
      Real.exp (Θ * φ (freq n)) * freq n ^ q *
        (coeff (wave u 0) n ^ 2 + coeff (velocity (wave u) 0) n ^ 2)) := by
  intro Θ q hΘ hq
  apply ((summable_nat_add_iff 1).mpr (hw Θ hΘ q hq)).congr
  intro n
  obtain ⟨h₁, h₂⟩ := hs.coefficients ha hb hs.2.2.start n
  rw [h₁, h₂, (hs.mode (n+1)).initialU, (hs.mode (n+1)).initialV, freq_cast]

end Damping.String
