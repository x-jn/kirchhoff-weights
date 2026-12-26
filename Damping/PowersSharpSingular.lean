module

public import Unified.JoinString
public import Damping.PowersSharpData

@[expose] public section

/-!
# Singular strings below the smooth and Gevrey thresholds

The lifetime and dissipated energy can be made arbitrarily small.
The data are chosen before the order and radius. Both the loss of a
strong trace and divergence of the higher norms hold on this very wave.
-/

noncomputable section

open Set Filter Real MeasureTheory Kirchhoff Kirchhoff.Threshold.Zero
open scoped Topology

namespace Damping.Powers

open Damping.LogWeights Damping.Terminal

variable {γ φ : ℝ → ℝ} {δ σ p τ ε : ℝ}

/-- The obstruction to continuation concerns the graph-continuous
spectral class, including a solution reaching the terminal time itself. -/
theorem short_counterexample (hγ : RegularDamping γ) (hφ : Weight φ)
    (hi : Waits.criterion γ φ < ⊤) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ (T : ℝ) (w : ℝ → ℝ → ℝ), T ∈ Ioo 0 τ ∧
      String.PhysicalSingularity γ φ T (1001/2) w ∧
      doubledEnergy w 0 = 2002000 ∧
      4 * (∫ s in Ico 0 T, String.spatialPower γ w s) < ε ∧
      ¬ DirichletSolution γ (w 0) (velocity w 0) ∧
      ∀ J : Set ℝ, J.OrdConnected → T ∈ J →
        ¬ ∃ u v, String.Solves γ J (data (w 0)) (data (velocity w 0)) u v := by
  have hfin := (Waits.finite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mpr hi
  obtain ⟨_,S,h,ht,he⟩ := short_strong_string hγ hφ hfin hτ hε
  have hn := fun n : ℕ => hγ.2.1 n (Nat.cast_nonneg n)
  refine ⟨S.time,S.field,⟨S.time_pos,ht⟩,?_,?_,he,
    S.no_dirichlet_solution hn,S.no_continuation hn⟩
  · convert h.physical using 1
    norm_num
  · rw [S.energy_initial]
    norm_num

/-- A smooth example for each strictly subcritical logarithmic
damping law. The kinetic dissipation is small on the whole lifetime. -/
theorem log_damping_counterexample (hp : 1/2 < p) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ (T : ℝ) (w : ℝ → ℝ → ℝ), T ∈ Ioo 0 τ ∧
      String.Classical (damping p) w T (w 0) (velocity w 0) ∧
      (∀ t ∈ Ico 0 T, ∀ b : ℝ, InDomain b (w t) ∧ InDomain b (velocity w t)) ∧
      IntegrableOn (String.spatialPower (damping p) w) (Ico 0 T) ∧
      4 * (∫ s in Ico 0 T, String.spatialPower (damping p) w s) < ε ∧
      NoStrongTrace w T ∧ ¬ DirichletSolution (damping p) (w 0) (velocity w 0) ∧
      ∀ b > (0 : ℝ),
        Tendsto (fun t => normSq (1/2+b) (w t) + normSq b (velocity w t)) (𝓝[<] T) atTop := by
  have hi := lt_top_iff_ne_top.mpr (mt (integral_log_damping p).mp hp.not_ge)
  obtain ⟨T,w,ht,h,_,he,hn,_⟩ := short_counterexample (regular_damping p)
    ⟨monotoneOn_const,fun _ _ => le_rfl⟩ hi hτ hε
  exact ⟨T,w,ht,h.equation,h.domains,h.lifetime.1,he,h.noTrace,hn,h.blowup⟩

/-- One choice of the iterated-log weight works for every larger
Gevrey order and every first-log exponent above one. -/
theorem sharp_trajectory (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ Q : Approximation (1/2000) (1001/2000) (power δ σ), ∃ S : Q.Trajectory,
      S.StrongConclusion (iteratedWeight σ 2) ∧ S.time < τ ∧
      4 * (∫ t in Ico 0 S.time, String.spatialPower (power δ σ) S.field t) < ε ∧
      SupercriticalString δ σ (String.unweight S.displacement 0) (String.slots S.speed 0)
        S.time (String.unweight S.displacement) (String.slots S.speed) ∧
      (∀ s r : ℝ, 0 < s → 0 < r →
        (Moment (S.field 0) (velocity S.field 0) s r ↔ critical σ < s)) ∧
      (∀ p r : ℝ, 0 < r → (Weights.InitialEnergy (criticalWeight σ p (max 4 (2*p))) r
        (S.field 0) (velocity S.field 0) ↔ 1 < p)) ∧
      ∀ p : ℝ, Weights.AllData (criticalWeight σ p (max 4 (2*p)))
        (S.field 0) (velocity S.field 0) ↔ 1 < p := by
  have hγ := (regular_iff hδ hσ).mpr (show σ < 1/2 by linarith)
  have hφ := iterated_weight hlt 2
  have hi := (integral_iterated_iff hδ hσ hlt 2).mpr (by norm_num)
  have hf := (Waits.finite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mpr hi
  obtain ⟨Q,S,h,ht,he⟩ := short_strong_string hγ hφ hf hτ hε
  exact ⟨Q,S,h,ht,he,Approximation.Trajectory.supercritical_of_iterated hδ hσ hlt h,
    Approximation.Trajectory.exact_exponents hδ hσ hlt h⟩

/-- The full logarithmic and Gevrey thresholds, the strong operator
equation and the energy obstruction on the same physical field. -/
theorem sharp_string (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ (T : ℝ) (w : ℝ → ℝ → ℝ), T ∈ Ioo 0 τ ∧
      String.PhysicalSingularity (power δ σ) (iteratedWeight σ 2) T (1001/2) w ∧
      doubledEnergy w 0 = 2002000 ∧
      4 * (∫ t in Ico 0 T, String.spatialPower (power δ σ) w t) < ε ∧
      (∀ s r : ℝ, 0 < s → 0 < r → (Moment (w 0) (velocity w 0) s r ↔ critical σ < s)) ∧
      (∀ p r : ℝ, 0 < r → (Weights.InitialEnergy (criticalWeight σ p (max 4 (2*p))) r
        (w 0) (velocity w 0) ↔ 1 < p)) ∧
      (∀ p : ℝ, Weights.AllData (criticalWeight σ p (max 4 (2*p)))
        (w 0) (velocity w 0) ↔ 1 < p) ∧
      NoStrongTrace w T ∧ ¬ DirichletSolution (power δ σ) (w 0) (velocity w 0) ∧
      (∀ J : Set ℝ, J.OrdConnected → T ∈ J →
        ¬ ∃ u v, String.Solves (power δ σ) J (data (w 0)) (data (velocity w 0)) u v) ∧
      ∃ U V W D : String.OperatorPath, String.StrongWave (power δ σ) w T U V W D ∧
        ¬ Dirichlet.HasGraphTrace T U V ∧
        ∀ b > (0 : ℝ), Tendsto (fun t => ‖U t (1/2+b)‖ ^ 2 + ‖V t b‖ ^ 2) (𝓝[<] T) atTop := by
  obtain ⟨_,S,h,ht,he,_,hm,hi,ha⟩ := sharp_trajectory hδ hσ hlt hτ hε
  obtain ⟨U,V,W,D,_,hs,_,_,_,hn,hb⟩ := h.operator
  have hg := fun n : ℕ => power_nonneg hδ.le σ (Nat.cast_nonneg n)
  refine ⟨S.time,S.field,⟨S.time_pos,ht⟩,?_,?_,he,hm,hi,ha,h.physical.noTrace,
    S.no_dirichlet_solution hg,S.no_continuation hg,U,V,W,D,hs,hn,hb⟩
  · convert h.physical using 1
    norm_num
  · rw [S.energy_initial]
    norm_num

/-- Direct string form of the supercritical conclusion. The pair f,g
precedes all positive radii, orders and powers in the quantifiers. -/
theorem gevrey_counterexample (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) :
    ∃ (f g : ℝ → ℝ) (T : ℝ) (w : ℝ → ℝ → ℝ),
      0 < T ∧ f = w 0 ∧ g = velocity w 0 ∧ String.Classical (power δ σ) w T f g ∧
      (∀ t ∈ Ico 0 T, ∀ b : ℝ, InDomain b (w t) ∧ InDomain b (velocity w t)) ∧
      (∀ s > critical σ, ∀ r > (0 : ℝ),
        Summable (fun n => exp (2*r*freq n^(1/s)) * coeff f n ^ 2) ∧
        Summable (fun n => exp (2*r*freq n^(1/s)) * coeff g n ^ 2)) ∧
      (∀ s r : ℝ, 0 < s → 0 < r → (Moment f g s r ↔ critical σ < s)) ∧
      NoStrongTrace w T ∧ ¬ DirichletSolution (power δ σ) f g ∧
      ∀ b > (0 : ℝ),
        Tendsto (fun t => normSq (1/2+b) (w t) + normSq b (velocity w t)) (𝓝[<] T) atTop := by
  obtain ⟨T,w,ht,h,_,_,hm,_,_,hn,he,_⟩ := sharp_string hδ hσ hlt one_pos one_pos
  have hc := zero_lt_one.trans_le (critical_range hσ hlt).1
  exact ⟨w 0,velocity w 0,T,w,ht.1,rfl,rfl,h.equation,h.domains,
    fun s hs r hr => ((hm s r (hc.trans hs) hr).mpr hs).components,hm,hn,he,h.blowup⟩

end Damping.Powers
