module

public import Damping.Split
public import Damping.SplitControl
public import Damping.OsgoodVariation

@[expose] public section

/-!
# Variation bound from the spectral estimates

A finite observation horizon needs no spectral gap. On an unbounded
interval a gap and a damping floor allow us to retain exponential decay
also in the high-frequency contribution, making the comparison integrable.
-/

noncomputable section
open Set MeasureTheory
namespace Damping.Split

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
  {w G E₀ : Y → ℝ} {E : ℝ → Y → ℝ} {φ δ S' : ℝ → ℝ}
  {J : Set ℝ} {A B L a c k : ℝ}

/-- The hypotheses concern the energy of the modes, its first moment,
the integrated damping loss and one frequency at a time. Nothing about
the variation near the right endpoint is assumed. -/
theorem variation_bound
    (hw : Measurable w) (hg : ∀ z, 0 ≤ G z)
    (he : ∀ t ∈ J, ∀ z, 0 ≤ E t z) (he₀ : ∀ z, 0 ≤ E₀ z)
    (hφ : MonotoneOn φ (Ici 1)) (hδ : MonotoneOn δ (Ici 1))
    (hφ₁ : 0 ≤ φ 1) (hδ₀ : ∀ l ≥ 1, 0 ≤ δ l)
    (hdom : ∀ z, 1 ≤ w z → δ (w z) ≤ G z)
    (hdiv : Osgood.Diverges (fun x => φ x + δ x) (Osgood.running δ))
    (hJ : J.OrdConnected) (h0 : (0 : ℝ) ∈ J) (hpos : J ⊆ Ici 0)
    (ha : 0 < a) (haJ : a ∈ J) (hc : 0 < c) (hk : 0 < k)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L) (hS : ContinuousOn S' J)
    (hfin : (∃ T : ℝ, ∀ t ∈ J, t ≤ T) ∨
      (∃ η > (0 : ℝ), ∀ᵐ z ∂ν, 1 ≤ w z ∧ η ≤ G z))
    (hf : IntegrableOn (fun z => w z * Real.exp (φ (w z)) * E₀ z) {z | 1 ≤ w z} ν)
    (hint : ∀ t ∈ J, Integrable (E t) ν ∧ Integrable (fun z => w z * E t z) ν ∧
      IntegrableOn (fun z => G z * E t z) {z | 1 ≤ w z} ν)
    (hrate : ∀ t ∈ J, L * |S' t| ≤ A * (∫ z, w z * E t z ∂ν))
    (hbound : ∀ t ∈ J, (∫ z, E t z ∂ν) ≤ B)
    (hd : ∀ t ∈ J, a ≤ t →
      IntervalIntegrable (fun s => ∫ z in {z | 1 ≤ w z}, G z * E s z ∂ν) volume a t ∧
      (∫ s in a..t, ∫ z in {z | 1 ≤ w z}, G z * E s z ∂ν) ≤ B)
    (hone : ∀ᵐ z ∂ν, 1 ≤ w z → ∀ t ∈ J,
      E t z ≤ 3 * E₀ z * Real.exp (c * (L * (∫ u in (0 : ℝ)..t, |S' u|)) - k * G z * t)) :
    ∃ M : ℝ, ∀ t ∈ J, L * (∫ u in (0 : ℝ)..t, |S' u|) ≤ M := by
  obtain ⟨η, hη, hgap, htime⟩ :
      ∃ η : ℝ, 0 ≤ η ∧ (η = 0 ∨ ∀ᵐ z ∂ν, 1 ≤ w z ∧ η ≤ G z) ∧
        ((η = 0 ∧ ∃ T : ℝ, ∀ t ∈ J, t ≤ T) ∨ 0 < η) := by
    rcases hfin with hb | ⟨η, hp, hg'⟩
    · exact ⟨0, le_rfl, Or.inl rfl, Or.inl ⟨rfl, hb⟩⟩
    · exact ⟨η, hp.le, Or.inr hg', Or.inr hp⟩
  let F := ∫ z in {z | 1 ≤ w z}, w z * Real.exp (φ (w z)) * E₀ z ∂ν
  have hn := Osgood.running_mono hδ₀
  have hn₁ := Osgood.running_pos hδ₀ le_rfl
  have hW : MonotoneOn (fun x => φ x + δ x) (Ici 1) :=
    fun _ hx _ hy hxy => add_le_add (hφ hx hy hxy) (hδ hx hy hxy)
  obtain ⟨M, hg'⟩ := time_control hA hB hn₁ hk hη F htime hd
  have hcut : 0 < min 1 (k*a) / c := by positivity
  refine Osgood.bounded_variation hdiv hW hn hn₁ hcut hJ h0 hpos haJ hL hS hg' ?_
  intro x hx t ht hat hy
  obtain ⟨hi, hm, hi'⟩ := hint t ht
  have hp := first_moment hw hg (he t ht) he₀ hi hm hi' hf hφ hδ hφ₁ hδ₀
    hdom ha hat hc hk hη hgap (hone.mono fun _ h hz => h hz t ht) hx hy
  exact (hrate t ht).trans (absorb_tail hA hn₁ (hn (mem_Ici.mpr le_rfl) hx hx)
    (Real.exp_pos _).le (hbound t ht) hp)

end Damping.Split
