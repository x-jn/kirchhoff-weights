module

public import Damping.TerminalWeak
public import Damping.SineStrongTerminal

@[expose] public section

/-!
# Operator, weak trace and integrated loss on a single trajectory

The same powers and damping multiplier solve the strong equation and
measure the entire dissipation. The terminal energy deficit is distinct
from this integral, even when the damping is identically zero.
-/

noncomputable section
namespace Damping.Terminal.Approximation

open Kirchhoff Set Filter MeasureTheory
open Damping.String
open scoped Topology

variable {β E G : ℝ} {γ φ : ℝ → ℝ} {P : Approximation β E γ}

namespace Trajectory

/-- The entire statement concerns one field, including its initial
data, mixed derivatives, weak terminal trace and Dirichlet powers. -/
structure StrongConclusion (S : P.Trajectory) (φ : ℝ → ℝ) : Prop where
  physical : PhysicalSingularity γ φ S.time ((E/2)/β) S.field
  mixed : MixedExpansion S.time (unweight S.displacement) ∧ MixedExpansion S.time (slots S.speed)
  compatible : ∀ t ∈ Ico 0 S.time,
    SpatialGevrey.Compatible (S.field t) ∧ SpatialGevrey.Compatible (velocity S.field t)
  weak : Tendsto (fun t => toWeakSpace ℝ _ (S.path t))
      (𝓝[<] S.time) (𝓝 (toWeakSpace ℝ _ S.trace))
  operator : ∃ U V W D L : OperatorPath,
    StrongWave γ S.field S.time U V W D ∧
    (∀ t ∈ Ico 0 S.time, Dirichlet.PowerFamily
        (dampedVelocity (fun z => √(γ z)) (velocity S.field t)) (L t) ∧
      (∀ q n, sineBasis.repr (L t q) n = √(γ (freq n)) * sineBasis.repr (V t q) n) ∧
      Dirichlet.energy (U t) (V t) + 4 * (∫ s in (0 : ℝ)..t, ‖L s 0‖ ^ 2) = E / β^2) ∧
    IntegrableOn (fun s => ‖L s 0‖ ^ 2) (Ico 0 S.time) ∧
    (∃ d ≥ (E / β^2) / 2,
      Tendsto (fun t => Dirichlet.energy (U t) (V t)) (𝓝[<] S.time)
        (𝓝 (Trace.energy S.trace + d)) ∧
      Trace.energy S.trace + d + 4 * (∫ s in Ico 0 S.time, ‖L s 0‖ ^ 2) = E / β^2) ∧
    ¬ Dirichlet.HasGraphTrace S.time U V ∧
    ∀ q : ℝ, 0 < q →
      Tendsto (fun t => ‖U t (1/2+q)‖ ^ 2 + ‖V t q‖ ^ 2) (𝓝[<] S.time) atTop

theorem strong (S : P.Trajectory) (hG : 0 ≤ G)
    (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) (hm : P.Moments φ) :
    S.StrongConclusion φ := by
  have ha : RapidOn S.time (positiveModes (unweight S.displacement)) :=
    S.normalized.rapidX.div_freq
  have hb : RapidOn S.time (positiveModes (slots S.speed)) := S.normalized.rapidV
  have h := (S.singularity hG hg hγ hm).2.2.2.2
  have H := S.solves.strong_wave ha hb hG hg
  let L := halfPath γ (slots S.speed)
  have heq : EqOn (spatialPower γ S.field) (fun t => ‖L t 0‖ ^ 2) (Ico 0 S.time) :=
    fun _ ht => (S.solves.loss_path ha hb hG hg hγ ht).2.1
  refine ⟨h,S.solves.mixed ha hb hG hg,
    fun _ ht => S.solves.compatible ha hb hG hg ht,S.weak_trace,
    _,_,_,_,L,H,?_,h.lifetime.1.congr_fun heq measurableSet_Ico,?_,H.terminal h⟩
  · intro t ht
    obtain ⟨hl,_,hr⟩ := S.solves.loss_path ha hb hG hg hγ ht
    refine ⟨hl,hr,?_⟩
    have hi := heq.mono (show uIcc 0 t ⊆ Ico 0 S.time by
      rw [uIcc_of_le ht.1]
      exact fun _ hs => ⟨hs.1,hs.2.trans_lt ht.2⟩)
    rw [← H.energy t ht,← intervalIntegral.integral_congr hi,← S.energy_initial]
    exact (h.loss t ht).2.2.2.2.2
  · obtain ⟨d,hd,ht,hl⟩ := S.defect h
    refine ⟨d,hd,ht.congr' ?_,?_⟩
    · filter_upwards [Ico_mem_nhdsLT S.time_pos] with t ht using H.energy t ht
    · rw [← setIntegral_congr_fun measurableSet_Ico heq]
      exact hl

end Trajectory

theorem strong (P : Approximation β E γ) (hγ : RegularDamping γ)
    (hφ : Weight φ) (hfin : Converges γ φ) (h : P.SparseBound φ) :
    ∃ S : P.Trajectory, S.StrongConclusion φ := by
  obtain ⟨S⟩ := P.extract
  obtain ⟨G,hG,hg⟩ := damping_bound_of_regular hγ
  exact ⟨S,S.strong hG hg (fun n => hγ.2.1 _ (by unfold freq; positivity))
    (h.moments hγ hφ hfin)⟩

end Damping.Terminal.Approximation
