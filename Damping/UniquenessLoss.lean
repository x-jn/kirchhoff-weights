module

public import Damping.UniquenessProjection
public import Damping.SpectralSeries

@[expose] public section

/-!
# Retained energy and passive clusters

A uniform budget on the accumulated loss and a summable bound on the
squared norms of the passive clusters give a strictly positive lower
bound on high-frequency mass. Only the supports and the Hilbert sums
of the actual gradient and velocity are used.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace Damping.SpectralTail

open Damping.Spectral Damping.Clusters

variable {H Y ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Y] {ν : Measure Y} {ω : Y → ℝ}
  {F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {A : H →ₗ.[ℝ] H}
  {u v : ℝ → H} {T E β r : ℝ} {τ p : ℕ → ℝ} {B : ι → Set ℝ}

def retained (E β : ℝ) : ℝ := min 1 (E / (2 * max 1 β + 1))

lemma retained_pos (hE : 0 < E) (β : ℝ) : 0 < retained E β := by
  have h : 0 < max 1 β := zero_lt_one.trans_le (le_max_left _ _)
  unfold retained
  positivity

omit [InnerProductSpace ℝ H] in
theorem retained_le_mass {X V : H} {L : ℝ}
    (hloss : L ≤ E / 2)
    (hbal : E - L = ‖V‖ ^ 2 + β * ‖X‖ ^ 2 + (‖X‖ ^ 2) ^ 2 / 2) :
    retained E β ≤ ‖X‖ ^ 2 + ‖V‖ ^ 2 := by
  let P := ‖X‖ ^ 2 + ‖V‖ ^ 2
  rcases le_total 1 P with h | h
  · exact (min_le_left _ _).trans h
  have hM : 0 < max 1 β := zero_lt_one.trans_le (le_max_left _ _)
  have hx : ‖X‖ ^ 2 ≤ P := le_add_of_nonneg_right (sq_nonneg _)
  have hq : (‖X‖ ^ 2) ^ 2 ≤ ‖X‖ ^ 2 := sq_le (sq_nonneg _) (hx.trans h)
  have hX := mul_le_mul_of_nonneg_right (le_max_right 1 β) (sq_nonneg ‖X‖)
  have hV := mul_le_mul_of_nonneg_right (le_max_left 1 β) (sq_nonneg ‖V‖)
  refine (min_le_right 1 _).trans ((div_le_iff₀ (by positivity : 0 < 2 * max 1 β + 1)).mpr ?_)
  linarith only [hloss, hbal, hq, hX, hV, sq_nonneg ‖V‖]

private theorem projection_le (hω : Measurable ω) {C : Set ℝ}
    (hC : MeasurableSet C) (F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (X : H) :
    ‖projection F ω hω C X‖ ≤ ‖X‖ := by
  rw [← F.norm_map, ← F.norm_map X]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [projection_ae F ω hω hC X] with y hy
  by_cases h : y ∈ ω ⁻¹' C <;> simp [hy, h]

/-- Apply Pythagoras to the two convergent series. An active band
lying above the cutoff contributes exactly zero at low frequencies. -/
theorem low_bound (hω : Measurable ω) (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    {X V : H} {x v : ι → H} {ε : ι → ℝ}
    (hx : HasSum x X) (hv : HasSum v V)
    (hsupp : ∀ i, projection F ω hω (B i) (x i) = x i ∧
      projection F ω hω (B i) (v i) = v i)
    (hε : ∀ i, 0 ≤ ε i) (hs : Summable ε)
    (halt : ∀ i, B i ⊆ Ici r ∨ ‖x i‖ ^ 2 + ‖v i‖ ^ 2 ≤ ε i) :
    ‖projection F ω hω (Iio r) X‖ ^ 2 + ‖projection F ω hω (Iio r) V‖ ^ 2 ≤ ∑' i, ε i := by
  let P := projection F ω hω (Iio r)
  have lowSq (f : ι → H) (Z : H) (hf : HasSum f Z)
      (hloc : ∀ i, projection F ω hω (B i) (f i) = f i) :
      HasSum (fun i => ‖P (f i)‖ ^ 2) (‖P Z‖ ^ 2) := by
    have hp (i : ι) : projection F ω hω (B i) (P (f i)) = P (f i) := by
      unfold P
      rw [projection_commute F ω hω (hB i) measurableSet_Iio, hloc i]
    exact sq_norm_hasSum (fun i j hij =>
      orthogonal_of_disjoint F ω hω (hB i) (hB j) (hd hij) (hp i) (hp j)) (hf.mapL P)
  refine hasSum_le ?_ ((lowSq x X hx fun i => (hsupp i).1).add
    (lowSq v V hv fun i => (hsupp i).2)) hs.hasSum
  intro i
  change ‖P (x i)‖ ^ 2 + ‖P (v i)‖ ^ 2 ≤ ε i
  rcases halt i with h | h
  · have hdis : Disjoint (Iio r) (B i) :=
      disjoint_left.mpr fun y hy hB => (show y < r from hy).not_ge (h hB)
    unfold P
    rw [projection_of_disjoint F ω hω measurableSet_Iio (hB i) hdis (hsupp i).1,
      projection_of_disjoint F ω hω measurableSet_Iio (hB i) hdis (hsupp i).2]
    simpa using hε i
  · exact (add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (projection_le hω measurableSet_Iio F (x i)) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (projection_le hω measurableSet_Iio F (v i)) 2)).trans h

/-- Complementation is exact even with atoms at the frequency cutoff.
In particular a mode at r belongs to the high side. -/
theorem high_mass_of_loss (hω : Measurable ω) {X U V : H} {L : ℝ}
    (hX : Multiplies F ω U X)
    (hloss : L ≤ E / 2)
    (hbal : E - L = ‖V‖ ^ 2 + β * ‖X‖ ^ 2 + (‖X‖ ^ 2) ^ 2 / 2)
    (hlow : ‖projection F ω hω (Iio r) X‖ ^ 2 + ‖projection F ω hω (Iio r) V‖ ^ 2 ≤
      retained E β / 2) :
    retained E β / 2 ≤ ∫ y in {y | r ≤ ω y}, mass (fun z => ω z • F U z) (F V) y ∂ν := by
  rw [projection_mass F hω measurableSet_Iio] at hlow
  have hm := mass_isometry F.toLinearIsometry (X := X) (V := V) (f := F X) (g := F V)
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  have hsplit := (integral_add_compl (hω (measurableSet_Iio (a := r))) hm.1).trans hm.2
  rw [← show (ω ⁻¹' Iio r)ᶜ = {y | r ≤ ω y} by ext y; simp]
  refine le_trans ?_ (le_of_eq (integral_congr_ae (f := mass (F X) (F V)) ?_))
  · linarith only [hsplit, hlow, retained_le_mass hloss hbal]
  · filter_upwards [ae_restrict_of_ae hX] with y hy
    simp only [mass, hy]

/-- The accumulated loss, the passive estimates, the powers and the
clock are assumed, but no lower estimate on the active mass is needed. -/
theorem terminal_of_loss (hA : Represents A F ω)
    (hτ : StrictMono τ) (h₀ : τ 0 = 0) (hlim : Tendsto τ atTop (𝓝 T))
    (hE : 0 < E) (hdiv : Tendsto p atTop atTop)
    (hpow : ∀ q : ℝ, 0 ≤ q → ∀ t ∈ Ico 0 T,
      InPower F ω q (u t) ∧ InPower F ω q (v t))
    (hB : ∀ i, MeasurableSet (B i)) (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    {ε : ι → ℝ} (hε : ∀ i, 0 ≤ ε i) (hs : Summable ε)
    (hsmall : ∑' i, ε i ≤ retained E β / 2)
    (hedge : ∀ j, ∀ t ∈ Ico (τ j) (τ (j + 1)),
      ∃ (X : H) (L : ℝ) (x z : ι → H),
        Multiplies F ω (u t) X ∧ L ≤ E / 2 ∧
        E - L = ‖v t‖ ^ 2 + β * ‖X‖ ^ 2 + (‖X‖ ^ 2) ^ 2 / 2 ∧
        HasSum x X ∧ HasSum z (v t) ∧
        (∀ i, projection F ω hA.1 (B i) (x i) = x i ∧
          projection F ω hA.1 (B i) (z i) = z i) ∧
        ∀ i, B i ⊆ Ici (p j) ∨ ‖x i‖ ^ 2 + ‖z i‖ ^ 2 ≤ ε i) :
    0 < T ∧ (∃ X : ℝ → H, (∀ t ∈ Ico 0 T, Multiplies F ω (u t) (X t)) ∧
      ∀ P Q, ¬ (Tendsto X (𝓝[<] T) (𝓝 P) ∧ Tendsto v (𝓝[<] T) (𝓝 Q))) ∧
    ∀ b : ℝ, 0 < b → ∃ U V : ℝ → H,
      (∀ t ∈ Ico 0 T, Multiplies F (fun y => (ω y) ^ (2 * (1 / 2 + b))) (u t) (U t) ∧
        Multiplies F (fun y => (ω y) ^ (2 * b)) (v t) (V t)) ∧
      Tendsto (fun t => ‖U t‖ ^ 2 + ‖V t‖ ^ 2) (𝓝[<] T) atTop := by
  refine terminal_operator (B := fun j _ => {y | p j ≤ ω y}) hA hτ h₀ hlim
    (half_pos (retained_pos hE β)) hdiv hpow
    (fun _ _ _ => Eventually.of_forall fun _ hy => hy) ?_
  intro j t ht
  obtain ⟨X,L,x,z,hX,hL,hbal,hx,hz,hsupp,halt⟩ := hedge j t ht
  exact high_mass_of_loss hA.1 hX hL hbal
    ((low_bound hA.1 hB hd hx hz hsupp hε hs halt).trans hsmall)

end Damping.SpectralTail
