module

public import Damping.FrictionSharp
public import Damping.FrictionSharpTrace

@[expose] public section

/-!
# Positive mass, graph domains and a quantitative terminal defect
-/

noncomputable section
open Set Filter MeasureTheory Kirchhoff
open scoped Topology

namespace Damping.Friction

/-- The negative answer for strong solutions, with D(A^∞) expressed
by operator domains of integer powers. All competitors are tested
against the vector equation in the real Hilbert space. -/
theorem open_problem_one (ε : ℝ) (he : 0 < ε) :
    ∃ x y : StringSpace,
      (∀ k : ℕ, x ∈ (powerOperator k).domain ∧ y ∈ (powerOperator k).domain) ∧
      ¬ ∃ U D A : ℝ → StringSpace,
        U 0 = x ∧ derivWithin U (Ici 0) 0 = y ∧
        ContDiffOn ℝ 2 U (Ici 0) ∧ ContDiffOn ℝ 1 (fun t => (U t,D t)) (Ici 0) ∧
        ContinuousOn (fun t => (U t,A t)) (Ici 0) ∧
        (∀ t ∈ Ici 0, (U t,D t) ∈ (powerOperator (1/2)).graph ∧
          (U t,A t) ∈ (powerOperator 1).graph) ∧
        ∀ t ∈ Ici 0, ε • derivWithin (derivWithin U (Ici 0)) (Ici 0) t +
          derivWithin U (Ici 0) t + (1 + ‖D t‖^2) • A t = 0 := by
  obtain ⟨x,y,hs,_,_,hn⟩ := ghisi_gobbino ε he
  refine ⟨x,y,?_,?_⟩
  · intro k
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hs k (Nat.cast_nonneg k)
    exact ⟨LinearPMap.mem_domain_iff.mpr ⟨a,(powerOperator_graph _ _ _).mpr ha⟩,
      LinearPMap.mem_domain_iff.mpr ⟨b,(powerOperator_graph _ _ _).mpr hb⟩⟩
  · rintro ⟨U,D,A,hx,hy,hU,hD,hA,hg,heq⟩
    exact hn ⟨U,(isStrong_iff_operator ε _ _ _ _).mpr
      ⟨mem_Ici.mpr le_rfl,hx,hy,hU,D,A,hD,hA,hg,heq⟩⟩

/-- One solution has short lifespan, arbitrarily little dissipation,
a fixed high-frequency energy floor and a large additional nonlinear
defect at the weak limit. All velocities in the energy coordinates
are multiplied by √ε. -/
theorem short_friction_defect {ε τ η : ℝ} (he : 0 < ε) (ht : 0 < τ) (hη : 0 < η) :
    ∃ (x y : StringSpace) (T : ℝ) (w : ℝ → ℝ → ℝ)
      (hd : ∀ t ∈ Ico 0 T, InDomain (1/2) (w t) ∧ InDomain 0 (velocity w t))
      (z : EnergySeq × EnergySeq) (D : ℝ),
      T ∈ Ioo 0 τ ∧ Obstruction ε T x y w ∧ NoStrongTrace w T ∧
      (¬ ∃ W, IsStrong ε (Ici 0) x y W) ∧
      massEnergy ε w 0 = 2002000 ∧
      (∀ t ∈ Ico 0 T, massEnergy ε w t ∈ Icc 1501500 2002000) ∧
      IntegrableOn (kinetic w) (Ico 0 T) ∧
      2 * (∫ t in Ico 0 T, kinetic w t) < η ∧
      (∀ R : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ F : Finset ℕ,
        (∀ n ∈ F, R ≤ Kirchhoff.freq n) ∧
        1001/2 ≤ ∑ n ∈ F, ((Kirchhoff.freq n * Kirchhoff.coeff (w t) n)^2 +
          (√ε * Kirchhoff.coeff (velocity w t) n)^2)) ∧
      Tendsto (fun t => toWeakSpace ℝ _ (massPath ε w T hd t))
        (𝓝[<] T) (𝓝 (toWeakSpace ℝ _ z)) ∧
      Trace.energy z ≤ 500500 ∧ 1001000 ≤ D ∧
      Tendsto (massEnergy ε w) (𝓝[<] T) (𝓝 (Trace.energy z + D)) ∧
      Trace.energy z + D + 2 * (∫ t in Ico 0 T, kinetic w t) = 2002000 := by
  obtain ⟨hg,hφ,hf⟩ := constant_criteria (delta_pos he)
  obtain ⟨Q,S,hS,hs,hsmall⟩ := Damping.short_strong_string hg hφ hf
    (show 0 < τ / √ε by positivity) hη
  obtain ⟨x,y,_,_,ho,hn⟩ := massWave_obstruction S he hS
  obtain ⟨hi,heq,_⟩ := massWave_loss S he hS ho
  obtain ⟨D,hD,hl,hbal⟩ := massWave_defect S he hS ho
  have henergy : (1001/2000 : ℝ) / (1/2000)^2 = 2002000 := by norm_num
  have hmin : 3 * (2002000 : ℝ) / 4 = 1501500 := by norm_num
  have hupper := S.trace_energy_le
  have hp := massWave_escape S he
  rw [henergy] at hbal
  rw [henergy,show (2002000:ℝ)/2 = 1001000 by norm_num] at hD
  rw [henergy,show (2002000:ℝ)/4 = 500500 by norm_num] at hupper
  rw [show (1001/2000:ℝ)/2/(1/2000) = 1001/2 by norm_num] at hp
  refine ⟨x,y,_,_,ho.energy_domains,S.trace,D,
    ⟨ho.positive,(lt_div_iff₀' (Real.sqrt_pos.mpr he)).mp hs⟩,ho,hn,ho.no_global,
    (massWave_initial S he).trans henergy,?_,hi,heq.trans_lt hsmall,
    hp,massWave_weak S he ho,hupper,hD,hl,hbal⟩
  intro t h
  simpa only [henergy,hmin] using massWave_bounds S he h

end Damping.Friction
