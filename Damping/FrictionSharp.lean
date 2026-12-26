module

public import Damping.FrictionSharpScale
public import Unified.JoinString

@[expose] public section

/-!
# Constant friction for each prescribed positive mass

The data are selected after fixing ε. The vector solution and every
competitor are taken in the strong class of (4.3). No conclusion about
continuation as a weak solution is required. The terminal time and the
dissipation over the whole lifetime can be made simultaneously small.
-/

noncomputable section
open Set Filter MeasureTheory Kirchhoff
open scoped Topology

namespace Damping.Friction

/-- Short physical lifespan with fixed initial energy, small total
friction loss and a positive scalar energy limit. -/
theorem short_friction {ε τ η : ℝ} (he : 0 < ε) (ht : 0 < τ) (hη : 0 < η) :
    ∃ (x y : StringSpace) (T : ℝ) (w : ℝ → ℝ → ℝ),
      T ∈ Ioo 0 τ ∧ Obstruction ε T x y w ∧ NoStrongTrace w T ∧
      (¬ ∃ W, IsStrong ε (Ici 0) x y W) ∧
      massEnergy ε w 0 = 2002000 ∧
      (∀ t ∈ Ico 0 T, massEnergy ε w t ∈ Icc 1501500 2002000) ∧
      IntegrableOn (kinetic w) (Ico 0 T) ∧
      2 * (∫ t in Ico 0 T, kinetic w t) < η ∧
      ∃ L ∈ Icc 1501500 2002000,
        Tendsto (massEnergy ε w) (𝓝[<] T) (𝓝 L) ∧
        L + 2 * (∫ t in Ico 0 T, kinetic w t) = 2002000 := by
  obtain ⟨hg,hφ,hf⟩ := constant_criteria (delta_pos he)
  obtain ⟨Q,S,hS,hs,hsmall⟩ := Damping.short_strong_string hg hφ hf
    (show 0 < τ / √ε by positivity) hη
  obtain ⟨x,y,_,_,ho,hn⟩ := massWave_obstruction S he hS
  obtain ⟨hi,heq,L,hL,hl,hbal⟩ := massWave_loss S he hS ho
  have henergy : (1001/2000 : ℝ) / (1/2000)^2 = 2002000 := by norm_num
  have hmin : 3 * (2002000 : ℝ) / 4 = 1501500 := by norm_num
  rw [henergy,hmin] at hL
  rw [henergy] at hbal
  refine ⟨x,y,_,_,⟨ho.positive,(lt_div_iff₀' (Real.sqrt_pos.mpr he)).mp hs⟩,ho,hn,
    ho.no_global,(massWave_initial S he).trans henergy,?_,hi,
    heq.trans_lt hsmall,L,hL,hl,hbal⟩
  intro t h
  simpa only [henergy,hmin] using massWave_bounds S he h

/-- Open problem 1 in the strong class. Both data have all nonnegative
power domains and even every radius of every Gevrey order above one.
The same pair has a local strong solution and no global strong solution. -/
theorem ghisi_gobbino (ε : ℝ) (he : 0 < ε) :
    ∃ x y : StringSpace,
      (∀ q : ℝ, 0 ≤ q → (∃ a, Dirichlet.Power q x a) ∧ (∃ b, Dirichlet.Power q y b)) ∧
      (∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r → ExpDomain s r x ∧ ExpDomain s r y) ∧
      (∃ T : ℝ, 0 < T ∧ ∃ U, IsStrong ε (Ico 0 T) x y U) ∧
      ¬ ∃ W, IsStrong ε (Ici 0) x y W := by
  obtain ⟨x,y,T,w,hT,ho,_,hn,_⟩ :=
    short_friction he (show (0:ℝ) < 1 by norm_num) (show (0:ℝ) < 1 by norm_num)
  obtain ⟨U,hU,_⟩ := ho.strong
  exact ⟨x,y,ho.smooth,ho.exponential,⟨T,hT.1,U,hU⟩,hn⟩

/-- The complete strong and classical conclusions on the same trajectory.
The two powers in the divergent expression are powers of the genuine
Dirichlet Laplacian. The terminal trace fails in its energy graph. -/
theorem strong_friction_short {ε τ η : ℝ} (he : 0 < ε) (ht : 0 < τ) (hη : 0 < η) :
    ∃ (x y : StringSpace) (T : ℝ) (w : ℝ → ℝ → ℝ)
        (U : ℝ → StringSpace) (P Q : ℝ → ℝ → StringSpace),
      T ∈ Ioo 0 τ ∧
      (∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r → ExpDomain s r x ∧ ExpDomain s r y) ∧
      (∀ q : ℝ, 0 ≤ q → (∃ a, Dirichlet.Power q x a) ∧ (∃ b, Dirichlet.Power q y b)) ∧
      ClassicalString ε T w (initialField (sineCoord x)) (initialField (sineCoord y)) ∧
      IsStrong ε (Ico 0 T) x y U ∧
      (∀ t ∈ Ico 0 T, U t =ᵐ[stringMeasure] w t ∧
        derivWithin U (Ico 0 T) t =ᵐ[stringMeasure] velocity w t) ∧
      (∀ t ∈ Ico 0 T, Dirichlet.PowerFamily (w t) (P t) ∧
        Dirichlet.PowerFamily (velocity w t) (Q t)) ∧
      (∀ b : ℝ, 0 < b →
        Tendsto (fun t => ‖P t (1/2 + b)‖^2 + ‖Q t b‖^2) (𝓝[<] T) atTop) ∧
      ¬ Dirichlet.HasGraphTrace T P Q ∧
      IsGreatest {S : ℝ | ∃ V, IsStrong ε (Ico 0 S) x y V} T ∧
      (¬ ∃ W, IsStrong ε (Icc 0 T) x y W) ∧
      (¬ ∃ W, IsStrong ε (Ici 0) x y W) ∧
      massEnergy ε w 0 = 2002000 ∧
      (∀ t ∈ Ico 0 T, massEnergy ε w t ∈ Icc 1501500 2002000) ∧
      IntegrableOn (kinetic w) (Ico 0 T) ∧
      2 * (∫ t in Ico 0 T, kinetic w t) < η ∧
      ∃ L ∈ Icc 1501500 2002000,
        Tendsto (massEnergy ε w) (𝓝[<] T) (𝓝 L) ∧
        L + 2 * (∫ t in Ico 0 T, kinetic w t) = 2002000 := by
  obtain ⟨x,y,T,w,hT,ho,hn,hg,hE⟩ := short_friction he ht hη
  obtain ⟨U,hU,hr⟩ := ho.strong
  obtain ⟨P,Q,hPQ,hnt,hl⟩ := ho.graph_limits hn
  exact ⟨x,y,T,w,U,P,Q,hT,ho.exponential,ho.smooth,ho.classical,
    hU,hr,hPQ,hl,hnt,ho.lifespan,ho.no_endpoint,hg,hE⟩

end Damping.Friction
