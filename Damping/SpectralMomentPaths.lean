module

public import Damping.SpectralMoments

@[expose] public section

/-!
# Uniform polynomial control of reconstructed profiles

The majorant is stated for integral powers at the upper endpoints.
Every nonnegative real power of the operator is covered by rounding
its frequency exponent upwards. The compact sets may be different on
different windows.
-/

noncomputable section
namespace Damping.Clusters.Windows
open MeasureTheory Set Filter Kirchhoff.Weights Kirchhoff.Weights.Cluster
open scoped Topology

variable {ι Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} (S : Windows ι U ω)
  {Ω : ι → Type*} [∀ i, TopologicalSpace (Ω i)] [∀ i, CompactSpace (Ω i)]
  (κ : ∀ i, C(↥(S.cell i), Ω i))

/-- Uniform-in-time bounds for the actual centre and its deviation on
the whole compact parameter set. -/
structure Controlled (J : Set ℝ) (z : ℝ → ι → Pair) (h : ℝ → Curves Ω) : Prop where
  centre : ∀ i, ContinuousOn (fun t => z t i) J
  deviation : ∀ i, ContinuousOn (fun t => h t i) J
  bound : ∀ p : ℕ, ∀ t ∈ J, ∃ b : ι → ℝ, Summable b ∧
    ∀ᶠ s in 𝓝[J] t, ∀ i, S.hi i ^ p * (‖z s i‖ + ‖h s i‖) ≤ b i

variable {S} {J : Set ℝ} {z : ℝ → ι → Pair} {h : ℝ → Curves Ω}

theorem Controlled.rapid_of_bound (hr : S.Controlled J z h) {f : ℝ → S.Profile}
    (hc : ∀ i, ContinuousOn (fun t => f t i) J)
    (hf : ∀ t i, ‖f t i‖ ≤ ‖z t i‖ + ‖h t i‖) :
    S.Rapid J f := by
  refine ⟨hc,?_⟩
  intro q _ t ht
  obtain ⟨p,hp⟩ := exists_nat_ge (2*q)
  obtain ⟨b,hb,he⟩ := hr.bound p t ht
  refine ⟨b,hb,?_⟩
  filter_upwards [he] with s hs i
  have hi := (S.positive i).trans (S.ordered i)
  have hpow := Real.rpow_le_rpow_of_exponent_le hi hp
  rw [Real.rpow_natCast] at hpow
  exact (mul_le_mul hpow (hf s i) (norm_nonneg _)
    (pow_nonneg (zero_le_one.trans hi) _)).trans (hs i)

theorem Controlled.position_rapid (hr : S.Controlled J z h) :
    S.Rapid J (fun t => S.position κ (z t) (h t)) := by
  refine hr.rapid_of_bound ?_ (fun t i => S.position_bound κ (z t) (h t) i)
  intro i
  have hs : ContinuousOn (fun t => ContinuousMap.const (Ω i) (z t i).1) J :=
    ContinuousMap.continuous_const'.comp_continuousOn (hr.centre i).fst
  exact (ContinuousMap.compCLM ℝ ℝ (κ i)).continuous.comp_continuousOn
    (hs.add (first.continuous.comp_continuousOn (hr.deviation i)))

theorem Controlled.velocity_rapid (hr : S.Controlled J z h) :
    S.Rapid J (fun t => S.velocity κ (z t) (h t)) := by
  refine hr.rapid_of_bound ?_ (fun t i => S.velocity_bound κ (z t) (h t) i)
  intro i
  have hs : ContinuousOn (fun t => ContinuousMap.const (Ω i) (z t i).2) J :=
    ContinuousMap.continuous_const'.comp_continuousOn (hr.centre i).snd
  exact (ContinuousMap.compCLM ℝ ℝ (κ i)).continuous.comp_continuousOn
    (hs.add (second.continuous.comp_continuousOn (hr.deviation i)))

/-- A finite reconstruction needs no assumption on uniform tails. -/
theorem controlled_finite [Fintype ι] (hz : ∀ i, ContinuousOn (fun t => z t i) J)
    (hh : ∀ i, ContinuousOn (fun t => h t i) J) :
    S.Controlled J z h := by
  refine ⟨hz,hh,?_⟩
  intro p t ht
  let F (i : ι) (s : ℝ) := S.hi i ^ p * (‖z s i‖ + ‖h s i‖)
  refine ⟨fun i => F i t + 1,(hasSum_fintype _).summable,?_⟩
  apply eventually_all.mpr
  intro i
  have hc : ContinuousOn (F i) J := continuousOn_const.mul ((hz i).norm.add (hh i).norm)
  exact ((hc t ht).tendsto.eventually (gt_mem_nhds (lt_add_one (F i t)))).mono
    fun _ hx => le_of_lt hx

variable [∀ i, MeasurableSpace (Ω i)] [∀ i, BorelSpace (Ω i)] [CompleteSpace H]

theorem Controlled.position_moments (hr : S.Controlled J z h) {t : ℝ} (ht : t ∈ J) :
    HasSum (fun i => moment (S.law κ i) (z t i).1 (first (h t i)))
      (‖S.total (S.position κ (z t) (h t))‖^2) :=
  S.position_hasSum κ (z t) (h t) ((hr.position_rapid κ).summable ht)

theorem Controlled.velocity_moments (hr : S.Controlled J z h) {t : ℝ} (ht : t ∈ J) :
    HasSum (fun i => moment (S.law κ i) (z t i).2 (second (h t i)))
      (‖S.total (S.velocity κ (z t) (h t))‖^2) :=
  S.velocity_hasSum κ (z t) (h t) ((hr.velocity_rapid κ).summable ht)

end Damping.Clusters.Windows
