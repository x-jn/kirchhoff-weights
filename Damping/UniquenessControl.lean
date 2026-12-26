module

public import Damping.UniquenessEdges
public import Damping.SpectralMomentPaths

@[expose] public section

/-!
# Local polynomial domination of the cluster centres and deviations

At every fixed time choose a later crossing. Only finitely many labels
are active before it. The passive estimates first pass to each limiting
edge, then give all the local majorants in the reconstruction.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Damping.SpectralTail

open Damping.Clusters Kirchhoff.Weights Kirchhoff.Weights.Cluster

variable {α ι : Type*} {l : Filter α} [l.NeBot] {T : ℝ} {τ : ℕ → ℝ}
  {τN : α → ℕ → ℝ} {A : ℕ → Finset ι} {b : ι → ℝ}

theorem weighted_majorant {w : ι → ℝ} {f : ℝ → ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hb : Summable (fun i => w i * b i))
    (hf : ∀ i, ContinuousOn (fun s => f s i) (Ico 0 T))
    (hτ : StrictMono τ) (h₀ : τ 0 = 0) (hlim : Tendsto τ atTop (𝓝 T))
    (hpass : ∀ j, ∀ s ∈ Ico (τ j) (τ (j+1)), ∀ i ∉ A j, f s i ≤ b i)
    (t : ℝ) (ht : t ∈ Ico 0 T) :
    ∃ d : ι → ℝ, Summable d ∧ ∀ᶠ s in 𝓝[Ico 0 T] t, ∀ i, w i * f s i ≤ d i := by
  classical
  obtain ⟨K,hK⟩ := (hlim.eventually (lt_mem_nhds ht.2)).exists
  let F := (Finset.range K).biUnion A
  let c := fun i => w i * f t i + 1
  let d := fun i => if i ∈ F then c i else w i * b i
  have hd : Summable (fun i => d i - w i * b i) := by
    refine summable_of_ne_finset_zero (s := F) fun i hi => ?_
    simp [d, hi]
  have hfin : ∀ᶠ s in 𝓝[Ico 0 T] t, ∀ i ∈ F, w i * f s i ≤ c i := by
    apply (eventually_all_finite F.finite_toSet).mpr
    intro i _
    exact (((hf i t ht).tendsto.const_mul (w i)).eventually
      (gt_mem_nhds (lt_add_one _))).mono fun _ h => le_of_lt h
  refine ⟨d, (hd.add hb).congr fun i => sub_add_cancel _ _, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hfin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hK)] with s hs hs' hsk i
  by_cases hi : i ∈ F
  · simpa only [d, ite_eq_left hi] using hs' i hi
  obtain ⟨j,_,hj⟩ := Damping.Terminal.cover_after hτ hlim (k := 0) (h₀.trans_le hs.1) hs.2
  have hjk : j < K := hτ.lt_iff_lt.mp (hj.1.trans_lt hsk)
  have hnot : i ∉ A j := fun h =>
    hi (Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hjk,h⟩)
  simpa only [d, ite_eq_right hi] using mul_le_mul_of_nonneg_left (hpass j s hj i hnot) (hw i)


variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Y]
  {ν : Measure Y} {ω : Y → ℝ} {F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {S : Windows ι F ω}
  {Ω : ι → Type*} [∀ i, TopologicalSpace (Ω i)] [∀ i, CompactSpace (Ω i)]
  {z : ℝ → ι → Pair} {h : ℝ → Curves Ω} {Z : α → ℝ → ι → Pair} {G : α → ℝ → Curves Ω}

theorem controlled_of_passive
    (hz : ∀ i, ContinuousOn (fun t => z t i) (Ico 0 T))
    (hh : ∀ i, ContinuousOn (fun t => h t i) (Ico 0 T))
    (hτ : StrictMono τ) (h₀ : τ 0 = 0) (hlim : Tendsto τ atTop (𝓝 T))
    (hmom : ∀ p : ℕ, Summable (fun i => S.hi i ^ p * b i))
    (hpass : ∀ j, ∀ s ∈ Ico (τ j) (τ (j+1)), ∀ i ∉ A j, ‖z s i‖ + ‖h s i‖ ≤ b i) :
    S.Controlled (Ico 0 T) z h := by
  refine ⟨hz,hh,fun p => ?_⟩
  exact weighted_majorant (w := fun i => S.hi i ^ p) (f := fun s i => ‖z s i‖ + ‖h s i‖)
    (fun i => pow_nonneg (zero_le_one.trans ((S.positive i).trans (S.ordered i))) _)
    (hmom p) (fun i => (hz i).norm.add (hh i).norm) hτ h₀ hlim hpass

theorem controlled_of_approximants
    (hz : ∀ i, ContinuousOn (fun t => z t i) (Ico 0 T))
    (hh : ∀ i, ContinuousOn (fun t => h t i) (Ico 0 T))
    (hτ : StrictMono τ) (h₀ : τ 0 = 0) (hlim : Tendsto τ atTop (𝓝 T))
    (hN : ∀ j, Tendsto (fun n => τN n j) l (𝓝 (τ j)))
    (hZ : ∀ t ∈ Ico 0 T, ∀ i, Tendsto (fun n => Z n t i) l (𝓝 (z t i)))
    (hG : ∀ t ∈ Ico 0 T, ∀ i, Tendsto (fun n => G n t i) l (𝓝 (h t i)))
    (hmom : ∀ p : ℕ, Summable (fun i => S.hi i ^ p * b i))
    (hpass : ∀ j, ∀ᶠ n in l, ∀ t ∈ Ico (τN n j) (τN n (j+1)), ∀ i ∉ A j,
      ‖Z n t i‖ + ‖G n t i‖ ≤ b i) :
    S.Controlled (Ico 0 T) z h := by
  let f := fun s i => ‖z s i‖ + ‖h s i‖
  let g := fun n s i => ‖Z n s i‖ + ‖G n s i‖
  have hf : ∀ i, ContinuousOn (fun s => f s i) (Ico 0 T) :=
    fun i => (hz i).norm.add (hh i).norm
  have hg : ∀ t ∈ Ico 0 T, ∀ i, Tendsto (fun n => g n t i) l (𝓝 (f t i)) :=
    fun t ht i => (hZ t ht i).norm.add (hG t ht i).norm
  have hg' (j : ℕ) : ∀ᶠ n in l, ∀ t ∈ Ico (τN n j) (τN n (j+1)), ∀ i ∉ A j,
      ‖g n t i‖ ≤ b i ∧ ‖g n t i‖ ≤ b i := by
    filter_upwards [hpass j] with n hn t ht i hi
    rw [Real.norm_of_nonneg (show 0 ≤ g n t i from add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact ⟨hn t ht i hi,hn t ht i hi⟩
  refine controlled_of_passive (A := A) hz hh hτ h₀ hlim hmom ?_
  intro j t ht i hi
  exact (le_abs_self _).trans (passive_limit (V := fun _ => ℝ)
    (X := g) (Z := g) (x := f) (z := f) hτ h₀ hlim hN hg hg hf hf hg' j t ht i hi).1

end Damping.SpectralTail
