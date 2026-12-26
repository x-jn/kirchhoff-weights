module

public import Weights.PhaseCertifiedString

@[expose] public section

/-!
# Simultaneously short lifetime and small dissipation

The scale chosen before finite shooting accounts for both bounds.
Both estimates refer to the same strong string solution, with its
original damping and initial energy.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Damping Damping.Clusters Damping.String Set Filter MeasureTheory
variable {γ φ : ℝ → ℝ}

theorem FiniteSteps.small (h : FiniteSteps γ φ)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ)
    {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ Q : Damping.Terminal.Approximation (1/2000) (1001/2000) γ,
      ∃ S : Q.Trajectory, S.StrongConclusion φ ∧ S.time < τ ∧
        4 * (∫ s in Ico 0 S.time, spatialPower γ S.field s) < ε := by
  obtain ⟨s,hs⟩ := Certified.exists_available hγ hφ hfin
  obtain ⟨μ,hμ,K,p,hp,z,hz,d,T,hd,hT,hb⟩ := h.scalar s hs
  let β : ℝ := 1/2000
  have hβ : 0 < β := by norm_num [β]
  obtain ⟨Q,hQ,hend,hcost⟩ := scalar_string_precise hγ (by norm_num) (by norm_num)
    (by positivity) hμ hd hT s.cap s.offset s.shift s.schedule s.windows hz.chosen hb
    (show 0 < τ/2/Real.sqrt β by positivity) (show 0 < ε/2*β^2 by positivity)
  obtain ⟨S,hS⟩ := Q.strong hγ hφ hfin hQ
  refine ⟨Q,S,hS,?_,?_⟩
  · have hh : S.T ≤ τ/2/Real.sqrt β :=
      le_of_tendsto S.ends (Eventually.of_forall fun n => hend (S.φ n))
    exact ((le_div_iff₀' (Real.sqrt_pos.mpr hβ)).mp hh).trans_lt (half_lt_self hτ)
  · have hpow := S.total_loss_le hcost hS.physical
    refine hpow.trans_lt ?_
    change ε/2 * β^2 / β^2 < ε
    rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hβ.ne')]
    exact half_lt_self hε

open scoped Topology

/-- A single undamped solution, with arbitrarily short lifetime and a
fixed initial energy. Its high-frequency mass is bounded from below
on the full left-hand filter at the singularity. -/
theorem FiniteSteps.short_string (h : FiniteSteps (fun _ => 0) φ)
    (hw : IsWeight φ) (hφ : FiniteWeight φ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (T : ℝ) (w : ℝ → ℝ → ℝ), T ∈ Ioo 0 τ ∧
      AllData φ (w 0) (velocity w 0) ∧ SmoothSolution w T (w 0) (velocity w 0) ∧
      (∀ t ∈ Ico 0 T, ∀ q : ℝ, InDomain q (w t) ∧ InDomain q (velocity w t)) ∧
      (∀ t ∈ Ico 0 T, doubledEnergy w t = 2002000) ∧
      (∀ R : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ F : Finset ℕ, (∀ n ∈ F, R ≤ freq n) ∧
        1001/2 ≤ ∑ n ∈ F, ((freq n * coeff (w t) n)^2 + coeff (velocity w t) n ^ 2)) ∧
      NoStrongTrace w T ∧
      ∀ σ : ℝ, 0 < σ →
        Tendsto (fun t => normSq (1/2+σ) (w t) + normSq σ (velocity w t)) (𝓝[<] T) atTop := by
  have hf : Converges (fun _ => 0) φ := by
    rwa [Threshold.converges_iff_profile,Threshold.profile_zero]
  obtain ⟨Q,S,hs,ht,_⟩ :=
    h.small Threshold.zero_regular (Threshold.weight_iff.mpr hw) hf hτ zero_lt_one
  have hp := hs.physical
  rw [show ((1001/2000:ℝ)/2)/(1/2000) = 1001/2 by norm_num] at hp
  refine ⟨S.time,S.field,⟨hp.time_pos,ht⟩,hp.data,hp.equation.undamped,hp.domains,
    ?_,hp.escape,hp.noTrace,hp.blowup⟩
  intro t hmem
  have he : doubledEnergy S.field t = doubledEnergy S.field 0 := by
    simpa [spatialPower,dampedVelocity,sineSeries] using (hp.loss t hmem).2.2.2.2.2
  rw [he,S.energy_initial]
  norm_num

end Kirchhoff.Weights.Phase.Atomic
