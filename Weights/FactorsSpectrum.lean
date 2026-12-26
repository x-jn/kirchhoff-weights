module

public import Weights.FactorsScale
public import Weights.DomainSpectrum

@[expose] public section

/-!
# Selecting spectral points without a gap or eigenvalue assumption

Intervals of any fixed displacement about the ideal frequencies are
eventually disjoint. The exact spectral points need only be relatively
dense. Every point in the smaller clusters satisfies the same bounds.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.Factors Cascade.PassiveRoute Filter Set

variable {p K : ℕ} [NeZero p] {a f g lo hi D : ℝ}
  {σ : Type*} {F : Family σ} {z : Param p} {S : Set ℝ}

def window (a f g : ℝ) (b : Values p) (R D : ℝ) (i : Label) : Set ℝ :=
  {x | |x - R * Ω a f g b i| ≤ D}

/-- Uniform in every point of the displaced intervals. -/
theorem Chosen.windows (H : Chosen F a f g lo hi K z) (hD : 0 ≤ D) :
    ∀ᶠ R : ℝ in atTop,
      let I := window a f g (factors z) R D
      Pairwise (fun i j => Disjoint (I i) (I j)) ∧ ∀ i, ∀ x ∈ I i,
        1 ≤ x ∧ f * lo / 2 * (R * a ^ i.1) ≤ x ∧ x ≤ 2 * (g * hi) * (R * a ^ i.1) ∧
        ∀ j : ℕ, |x / (R * a ^ j) - Ω a f g (factors z) i / a ^ j| ≤ D / (R * a ^ j) := by
  have h₀ := mul_pos H.lower H.low
  filter_upwards [H.displaced hD, eventually_ge_atTop (2/(f*lo))] with R h hR
  intro I
  have hpos : 0 < R := (div_pos zero_lt_two h₀).trans_le hR
  let A := Ω a f g (factors z)
  have hm (i : Label) : R * A i ∈ I i := by
    change |R * A i - R * A i| ≤ D
    rwa [sub_self,abs_zero]
  constructor
  · intro i j hij
    refine disjoint_left.mpr fun x hxi hxj => ?_
    let u (k : Label) := if k = i ∨ k = j then x else R * A k
    have hu (k : Label) : u k ∈ I k := by
      unfold u
      split
      · rename_i he
        rcases he with rfl|rfl
        · exact hxi
        · exact hxj
      · exact hm k
    exact hij ((h u hu).1 (by simp [u]))
  · intro i x hx
    let u (k : Label) := if k = i then x else R * A k
    have hu (k : Label) : u k ∈ I k := by
      unfold u
      split
      · rename_i he
        exact he.symm ▸ hx
      · exact hm k
    obtain ⟨_,_,hb,hr⟩ := h u hu
    have h₁ : 1 ≤ f * lo / 2 * (R * a ^ i.1) := by
      have hg := (div_le_iff₀ h₀).mp hR
      have hmin := le_mul_of_one_le_right hpos.le (one_le_pow₀ (n := i.1) H.grows.le)
      linarith [mul_le_mul_of_nonneg_left hmin h₀.le]
    have he : u i = x := by simp [u]
    rw [← he]
    exact ⟨h₁.trans (hb i).1,(hb i).1,(hb i).2,fun j => hr j i⟩

/-- Simultaneous selection of positive distinct spectral points.
Every cluster of radius at most one is covered with D = C + 1. -/
theorem Chosen.spectral (H : Chosen F a f g lo hi K z) (hS : RelativelyDense S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      let A := Ω a f g (factors z)
      let I := window a f g (factors z) R (C+1)
      ∃ w : Label → ℝ, Function.Injective w ∧ (∀ i, w i ∈ S ∧ |w i - R * A i| ≤ C) ∧
        (∀ i, I i ⊆ Ici 1) ∧
        ∀ d : Label → ℝ, (∀ i, d i ≤ 1) →
          let B := fun i => Icc (w i - d i) (w i + d i)
          Pairwise (fun i j => Disjoint (B i) (B j)) ∧ ∀ i, B i ⊆ I i := by
  obtain ⟨C,hC,r,hr,h⟩ := hS
  have hmin := mul_pos H.lower H.low
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (r / (f*lo)), H.displaced hC.le,
    H.windows (show 0 ≤ C+1 by positivity)] with R hR hd hi
  intro A I
  have hp := (div_pos hr hmin).trans_le hR
  have hm (i : Label) : r ≤ R * A i := by
    have hb : f*lo ≤ A i :=
      (le_mul_of_one_le_right hmin.le (one_le_pow₀ H.grows.le)).trans (H.bounds i).1
    exact ((div_le_iff₀ hmin).mp hR).trans (mul_le_mul_of_nonneg_left hb hp.le)
  choose w hw he using fun i => h _ (hm i)
  refine ⟨w,(hd w he).1,fun i => ⟨hw i,he i⟩,fun i _ hx => (hi.2 i _ hx).1,?_⟩
  intro d hD B
  have hs (i : Label) : B i ⊆ I i := by
    intro x hx
    have ht : |x - w i| ≤ 1 := abs_le.mpr
      ⟨by linarith [hx.1,hD i],by linarith [hx.2,hD i]⟩
    exact (abs_sub_le _ (w i) _).trans ((add_le_add ht (he i)).trans_eq (add_comm _ _))
  exact ⟨fun i j hij => (hi.1 hij).mono (hs i) (hs j),hs⟩

end Kirchhoff.Weights.Coupled
