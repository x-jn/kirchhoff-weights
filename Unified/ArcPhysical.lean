module

public import Unified.ArcLemma
public import Damping.ArcsOutputs
public import Damping.TransferWeights
public import Damping.TransferInitial

@[expose] public section

/-!
# The physical rates for arbitrary finite supports

After fixing the family of clock schedules, every sufficiently
large R works at once for all generations, choices of supports
and choices of the individual frequencies in the physical box.
The radius δ can be chosen before this last lower bound on R.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc

open Damping.Arcs Damping.Waits Damping.Transfer.Modal Filter
open Stage (Schedule total)
open scoped Topology

structure ScaleReady (a R β L δ : ℝ) (U S H : ℕ → ℝ) : Prop where
  schedule : Schedule a R U S H
  input : ∀ j, err U R a j ≤ δ
  shift : 2 * (L * total a R U H)^2 ≤ β

variable {a R β L δ : ℝ} {U S H : ℕ → ℝ}

theorem large_clocks {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}
    (h : Stage.Family a 𝒰 𝒮 ℋ) (hβ : 0 < β) (hd : 0 < δ) (L : ℝ) :
    ∀ᶠ R in atTop, ScaleReady a R β L δ (𝒰 R) (𝒮 R) (ℋ R) := by
  have ht := h.total_tendsto
  have hu : Tendsto (fun R => 2 * (L * total a R (𝒰 R) (ℋ R))^2) atTop (𝓝 0) := by
    simpa using (((ht.const_mul L).pow 2).const_mul 2)
  filter_upwards [h.schedules,ht.eventually (ge_mem_nhds hd),
    hu.eventually (ge_mem_nhds hβ)] with R hR hc hk
  exact ⟨hR,fun j => (hR.err_le j).trans hc,hk⟩

variable {ι : Type*} [DecidableEq ι] {B A : Finset ι}
  {gen : ι → ℕ} {ω η : ι → ℝ} {γ : ℝ → ℝ} {j : ℕ} {K M T E E' : ℝ}
  {P Q : ι → ℝ → ℝ}

theorem physical_band
    (p : Damping.Transfer.Modal.Box a R β K L M U S H gen ω γ (B ∪ A) A j)
    (hB : Disjoint B A) (hn : A.card ≤ 3) (ht : 0 ≤ T)
    (he : ∀ i ∈ A, |η i| ≤ K)
    (hd : ∀ i ∈ A, |relative a R j ω i - η i| ≤ err U R a j) :
    Band B A β M T (err U R a j) (weight a R gen A) (cost a R gen A)
      (relative a R j ω) (decay a R β j ω γ) η := by
  refine ⟨hB,hn,p.window ht,p.difference,
    fun _ hi => cost_active hi _ _ _,fun _ hi => ite_eq_left hi,?_,hd,?_,
    fun i hi => (he i hi).trans p.bound,?_⟩
  · intro i hi
    rw [weight,ite_eq_right (Finset.disjoint_left.mp hB hi)]
    exact one_le_pow₀ (p.unit _)
  · intro i hi
    exact p.passive (Finset.subset_union_left hi) (Finset.disjoint_left.mp hB hi)
  · intro i hi
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (he i hi) _).trans p.size

theorem physical_fourth (hB : Disjoint B A) (a R : ℝ) (gen : ι → ℕ)
    (P Q : ι → ℝ → ℝ) :
    inputFourth B (weight a R gen A) P Q = fourth a R gen (B ∪ A) A P Q := by
  have he : (B ∪ A) \ A = B := by
    ext i
    rw [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h,Finset.disjoint_left.mp hB h⟩⟩
  rw [fourth,he]
  unfold inputFourth quadratic
  apply Finset.sum_congr rfl
  intro i hi
  change weight a R gen A i ^ 2 * (P i 0 ^ 2 + Q i 0 ^ 2) =
    Damping.Waits.freq R a (gen i) ^ 4 * (P i 0 ^ 2 + Q i 0 ^ 2)
  have hw : weight a R gen A i = Damping.Waits.freq R a (gen i) ^ 2 :=
    ite_eq_right (Finset.disjoint_left.mp hB hi)
  rw [hw,← pow_mul]

theorem ScaleReady.near (h : ScaleReady a R β L δ U S H)
    {i : A} {z b : Kirchhoff.Modal.Mark.Chart ↥A}
    (hB : Disjoint B A) (he : |E'-E| ≤ δ)
    (hN : fourth a R gen (B ∪ A) A P Q ≤ δ^2)
    (hz : ∀ l, l ≠ i → ‖z l - b l‖ ≤ δ) (j : ℕ) :
    Near B A (weight a R gen A) P Q E E' (err U R a j) δ i z b :=
  ⟨h.input _,he,(physical_fourth hB _ _ _ _ _).trans_le hN,hz⟩

theorem ScaleReady.ratio (h : ScaleReady a R β L δ U S H)
    (p : Damping.Transfer.Modal.Box a R β K L M U S H gen ω γ (B ∪ A) A j)
    {i : ι} (hi : i ∈ B ∪ A) :
    let k := Real.sqrt β * γ (ω i) / ω i
    0 ≤ k ∧ |k| ≤ 1 ∧ 2*k^2 ≤ β ∧ decay a R β j ω γ i = relative a R j ω i * k := by
  have hp := h.schedule
  have hr : decay a R β j ω γ i / relative a R j ω i = Real.sqrt β * γ (ω i) / ω i :=
    damping_ratio_eq hp.rpos hp.growth (p.pos i hi) j
  have hd := damping_ratio_le hp.rpos hp.growth p.upper (p.pos i hi) (p.lo i hi)
    (p.sign i hi) (p.drag i hi _ (p.hi i hi)) j
  rw [damping_ratio_eq hp.rpos hp.growth (p.pos i hi)] at hd
  have hk := hd.trans (mul_le_mul_of_nonneg_left (hp.err_le _) (zero_le_one.trans p.dual))
  have hn := div_nonneg (mul_nonneg (Real.sqrt_nonneg β) (p.sign i hi)) (p.pos i hi).le
  obtain ⟨h₁,h₂⟩ := (p.window (le_refl 0)).ratio hi
  rw [hr] at h₁ h₂
  exact ⟨hn,h₁,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hk 2)
    (by norm_num : (0:ℝ) ≤ 2)).trans h.shift,h₂⟩

end Kirchhoff.Unified.Arc
