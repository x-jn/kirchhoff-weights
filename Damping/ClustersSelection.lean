module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

/-!
# Simultaneous localisation of spectral frequency and damping

All statements use actual closed intervals. Their centres are spectral points,
which need not be eigenvalues. The hypotheses on `P` in `projected_clusters`
are the support and idempotence properties of a spectral resolution.
No finite-dimensionality or atomicity is assumed.
-/

noncomputable section

namespace Damping.Clusters

open Set

variable {γ : ℝ → ℝ} {θ : ℝ}

private theorem ratio_linear
    (hγ : ∀ x ≥ 1, 0 ≤ γ x) (hθ : θ ≤ 1)
    (hr : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x * (1 + γ y) ≤ y * (1 + γ x) := by
  have hy := hx.trans hxy
  have gx := hγ x hx
  have gy := hγ y hy
  have h := (div_le_div_iff₀ (by linarith : 0 < 1 + γ x)
    (by linarith : 0 < 1 + γ y)).mp (hr hx hy hxy)
  have px := zero_lt_one.trans_le hx
  have py := zero_lt_one.trans_le hy
  have hpow := Real.rpow_le_rpow px.le hxy (sub_nonneg.mpr hθ)
  have hm := mul_le_mul hpow h (by positivity) (by positivity)
  rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add px, ← Real.rpow_add py,
    sub_add_cancel, Real.rpow_one, Real.rpow_one] at hm
  exact hm

/-- On the entire high-frequency axis the damping is Lipschitz. -/
theorem damping_lipschitz
    (hγ : ∀ x ≥ 1, 0 ≤ γ x) (hm : MonotoneOn γ (Ici 1)) (hθ : θ ≤ 1)
    (hr : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |γ x - γ y| ≤ (1 + γ 1) * |x - y| := by
  have ordered : ∀ u v : ℝ, 1 ≤ u → u ≤ v → γ v - γ u ≤ (1 + γ 1) * (v - u) := by
    intro u v hu huv
    have h1 := ratio_linear hγ hθ hr le_rfl hu
    have h2 := ratio_linear hγ hθ hr hu huv
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hu)
    have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr huv)
    linarith
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (hm hx hy h)), abs_of_nonpos (sub_nonpos.mpr h),
      neg_sub, neg_sub]
    exact ordered x y hx h
  · rw [abs_of_nonneg (sub_nonneg.mpr (hm hy hx h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered y x hy h

/-- Shrinking the radius retains the full spectral centre and controls
the diameter in both coordinates of the graph of the damping. -/
def band (γ : ℝ → ℝ) (b c : ℝ) : Set ℝ :=
  Icc (c - b / (2 * (1 + γ 1))) (c + b / (2 * (1 + γ 1)))

theorem band_bounds
    (hγ : ∀ x ≥ 1, 0 ≤ γ x) (hm : MonotoneOn γ (Ici 1)) (hθ : θ ≤ 1)
    (hr : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    {b c : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hc : 2 ≤ c) :
    c ∈ band γ b c ∧ band γ b c ⊆ Ici 1 ∧
    (∀ x ∈ band γ b c, ∀ y ∈ band γ b c, |x-y| ≤ b ∧ |γ x - γ y| ≤ b) := by
  have hg := hγ 1 le_rfl
  have hd : 0 < 2 * (1 + γ 1) := by linarith
  have hp := div_pos hb hd
  have hr1 : b / (2 * (1 + γ 1)) ≤ b / 2 := by
    exact div_le_div_of_nonneg_left hb.le (by norm_num) (by linarith)
  have hsub : band γ b c ⊆ Ici 1 := by
    intro x hx
    exact show 1 ≤ x from (by linarith [hx.1])
  refine ⟨⟨by linarith, by linarith⟩, hsub, ?_⟩
  intro x hx y hy
  have hdist : |x-y| ≤ 2 * (b / (2 * (1 + γ 1))) := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  refine ⟨by linarith, (damping_lipschitz hγ hm hθ hr (hsub hx) (hsub hy)).trans ?_⟩
  calc
    _ ≤ (1 + γ 1) * (2 * (b / (2 * (1 + γ 1)))) :=
      mul_le_mul_of_nonneg_left hdist (by linarith)
    _ = b := by rw [← mul_assoc, mul_comm (1 + γ 1) 2, mul_div_cancel₀ _ hd.ne']

variable {ι H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A nonzero bounded projection has a unit vector in its range. -/
theorem exists_projected_unit (P : H →L[ℝ] H) (hne : P ≠ 0)
    (hp : ∀ v, P (P v) = P v) :
    ∃ g, ‖g‖ = 1 ∧ P g = g := by
  have hn : ∃ v, P v ≠ 0 := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  obtain ⟨v, hv⟩ := hn
  refine ⟨‖P v‖⁻¹ • P v, ?_, by rw [map_smul, hp]⟩
  simpa using (norm_smul_inv_norm (𝕜 := ℝ) hv)

/-- Simultaneous choice for any collection of separated targets `p`.
The support hypothesis asks for a nonzero interval projection at every
positive radius. No assumption is made about projections onto singletons. -/
theorem projected_clusters (S : Set ℝ) (P : Set ℝ → H →L[ℝ] H)
    (hsupp : ∀ c ∈ S, ∀ r > 0, P (Icc (c-r) (c+r)) ≠ 0)
    (hproj : ∀ B, MeasurableSet B → ∀ v, P B (P B v) = P B v)
    (hγ : ∀ x ≥ 1, 0 ≤ γ x) (hm : MonotoneOn γ (Ici 1)) (hθ : θ ≤ 1)
    (hr : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    {C L : ℝ} (hrel : ∀ t ≥ L, ∃ ω ∈ S, |ω-t| ≤ C)
    (p b : ι → ℝ) (hp : ∀ i, L ≤ p i) (hp' : ∀ i, C + 2 ≤ p i)
    (hsep : ∀ i j, i ≠ j → 2*C + 2 < |p i - p j|)
    (hb : ∀ i, 0 < b i) (hb' : ∀ i, b i ≤ 1) :
    ∃ (ω : ι → ℝ) (g : ι → H),
      (∀ i, ω i ∈ S ∧ |ω i - p i| ≤ C ∧ ω i ∈ band γ (b i) (ω i) ∧
        band γ (b i) (ω i) ⊆ Ici 1 ∧
        (∀ x ∈ band γ (b i) (ω i), ∀ y ∈ band γ (b i) (ω i),
          |x-y| ≤ b i ∧ |γ x - γ y| ≤ b i) ∧
        ‖g i‖ = 1 ∧ P (band γ (b i) (ω i)) (g i) = g i) ∧
      Pairwise (fun i j => Disjoint (band γ (b i) (ω i)) (band γ (b j) (ω j))) := by
  choose ω hω hclose using fun i => hrel (p i) (hp i)
  have hω' (i) : 2 ≤ ω i := by linarith [(abs_le.mp (hclose i)).1, hp' i]
  have hband (i) := band_bounds hγ hm hθ hr (hb i) (hb' i) (hω' i)
  have hunit (i) : ∃ g, ‖g‖ = 1 ∧ P (band γ (b i) (ω i)) g = g := by
    have hg := hγ 1 le_rfl
    apply exists_projected_unit
    · exact hsupp _ (hω i) _ (div_pos (hb i) (by linarith))
    · exact hproj _ isClosed_Icc.measurableSet
  choose g hg hPg using hunit
  refine ⟨ω, g, fun i => ⟨hω i, hclose i, (hband i).1,
    (hband i).2.1, (hband i).2.2, hg i, hPg i⟩, ?_⟩
  intro i j hij
  rw [Set.disjoint_left]
  intro x hi hj
  have hxi := abs_le.mp ((hband i).2.2 _ hi _ (hband i).1).1
  have hxj := abs_le.mp ((hband j).2.2 _ hj _ (hband j).1).1
  have hci := abs_le.mp (hclose i)
  have hcj := abs_le.mp (hclose j)
  apply (hsep i j hij).not_ge
  rw [abs_le]
  constructor <;> linarith [hb' i, hb' j]

end Damping.Clusters
