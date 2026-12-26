module

public import Weights.ClusterEnergy
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Sequences

@[expose] public section

/-!
# Compactness for countably many compact parameter balls

The Lipschitz and sup bounds may depend on the label. Compactness is
applied on the product of the time interval and that label's compact
parameter set. No compactness of balls in a space of continuous
functions is used.
-/

noncomputable section
namespace Damping.Clusters

open Set Filter Metric Kirchhoff.Weights.Cluster
open scoped Topology NNReal

theorem compact_lipschitz {X E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [ProperSpace E] (K : ℝ≥0) (R : ℝ) :
    IsCompact { f : C(X,E) | LipschitzWith K f ∧ ∀ x, ‖f x‖ ≤ R } := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have he :
        ContinuousMap.toFun '' { f : C(X,E) | LipschitzWith K f ∧ ∀ x, ‖f x‖ ≤ R } =
          {f : X → E | LipschitzWith K f} ∩ {f : X → E | ∀ x, f x ∈ closedBall 0 R} := by
      ext f
      constructor
      · rintro ⟨g,⟨hg,hg'⟩,rfl⟩
        exact ⟨hg,fun x => by simpa only [mem_closedBall, dist_zero_right] using! hg' x⟩
      rintro ⟨hf,hf'⟩
      exact ⟨⟨f,hf.continuous⟩,⟨hf,fun x => by
        simpa only [mem_closedBall, dist_zero_right] using! hf' x⟩,rfl⟩
    rw [he, inter_comm]
    exact (isCompact_pi_infinite fun _ => isCompact_closedBall (0:E) R).inter_right
      (isClosed_setOfPred_lipschitzWith K)
  exact (LipschitzWith.uniformEquicontinuous _ K fun f => f.property.1).equicontinuous

variable {ι : Type*} [Countable ι] {Ω : ι → Type*}
  [∀ i, MetricSpace (Ω i)] [∀ i, CompactSpace (Ω i)]
  {B : ℝ} {G : ℕ → ℝ → Curves Ω} {K : ι → ℝ≥0} {R : ι → ℝ}

/-- One subsequence works for every label, uniformly on the time
interval with values in the sup norm on its whole parameter set. -/
theorem extract_packets
    (hK : ∀ i n, LipschitzWith (K i)
      (fun p : ↥(Icc 0 B) × Ω i => G n p.1.val i p.2))
    (hR : ∀ i n, ∀ t ∈ Icc 0 B, ∀ q : Ω i, ‖G n t i q‖ ≤ R i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℝ → Curves Ω,
      (∀ i, ContinuousOn (fun t => h t i) (Icc 0 B)) ∧
      ∀ i, TendstoUniformlyOn (fun n t => G (φ n) t i) (fun t => h t i) atTop (Icc 0 B) := by
  classical
  let X := fun i => ↥(Icc 0 B) × Ω i
  let f : ℕ → ∀ i, C(X i,Pair) := fun n i => ⟨_, (hK i n).continuous⟩
  let S := fun i => {g : C(X i,Pair) | LipschitzWith (K i) g ∧ ∀ x, ‖g x‖ ≤ R i}
  have hS : ∀ i, IsCompact (S i) := fun _ => compact_lipschitz _ _
  have hf : ∀ n i, f n i ∈ S i :=
    fun n i => ⟨hK i n,fun p => hR i n _ p.1.property p.2⟩
  obtain ⟨g,_,φ,hφ,hg⟩ := (isCompact_pi_infinite hS).tendsto_subseq (x := f) hf
  let h : ℝ → Curves Ω := fun t i =>
    if ht : t ∈ Icc 0 B then (g i).curry ⟨t,ht⟩ else 0
  have he (i : ι) : (fun t : ↥(Icc 0 B) => h t.val i) = (g i).curry := by
    funext t
    exact dite_eq_left t.property
  refine ⟨φ,hφ,h,?_,?_⟩
  · intro i
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun t : ↥(Icc 0 B) => h t.val i)
    rw [he]
    exact (g i).curry.continuous
  intro i
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  change TendstoUniformly (fun n (t : ↥(Icc 0 B)) => G (φ n) t.val i)
    (fun t => h t.val i) atTop
  rw [he]
  have ht : Tendsto (fun n => (f (φ n) i).curry) atTop (𝓝 (g i).curry) :=
    (ContinuousMap.continuous_curry.tendsto _).comp (tendsto_pi_nhds.mp hg i)
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp ht

end Damping.Clusters
