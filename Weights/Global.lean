module

public import Weights.GlobalSine
public import Weights.GlobalStrong

@[expose] public section

/-! # Global existence for a divergent weight -/

noncomputable section
namespace Kirchhoff.Weights
open Set Filter MeasureTheory
open scoped Topology lp

/-- The curves are the sine images of A^(3/4)u, A^(1/4)v, A^(1/4)u
and A^(-1/4)v. The last derivative is the equation in D(A^(1/4))*. -/
def StrongEvolution (u v : ℝ → ℝ → ℝ) : Prop :=
  ∃ X V Q P : ℝ → ℓ²(ℕ, ℝ),
    Represents (fun t n => Real.sqrt (freq n) * (freq n * coeff (u t) n)) X ∧
    Represents (fun t n => Real.sqrt (freq n) * coeff (v t) n) V ∧
    Represents (fun t n => freq n * coeff (u t) n / Real.sqrt (freq n)) Q ∧
    Represents (fun t n => coeff (v t) n / Real.sqrt (freq n)) P ∧
    ContinuousOn X (Ici 0) ∧ ContinuousOn V (Ici 0) ∧
    ContinuousOn Q (Ici 0) ∧ ContinuousOn P (Ici 0) ∧
    (∀ t ≥ 0, HasDerivWithinAt Q (V t) (Ici 0) t) ∧
    ∀ t ≥ 0, HasDerivWithinAt P
      ((-(1 + ∑' n, (freq n * coeff (u t) n)^2)) • X t) (Ici 0) t

def GlobalString (f g : ℝ → ℝ) : Prop :=
  ∃ u v : ℝ → ℝ → ℝ, u 0 =ᵐ[stringMeasure] f ∧ v 0 =ᵐ[stringMeasure] g ∧
    StringEvolution u v ∧ StrongEvolution u v

variable {φ : ℝ → ℝ} {f g : ℝ → ℝ} {r : ℝ}

/-- The original, possibly discontinuous weight propagates at each finite time. -/
theorem global_weighted (hφ : IsWeight φ) (hdiv : ¬ FiniteWeight φ)
    (hr : 0 < r) (hd : InitialEnergy φ r f g) :
    ∃ u v : ℝ → ℝ → ℝ, u 0 =ᵐ[stringMeasure] f ∧ v 0 =ᵐ[stringMeasure] g ∧
      StringEvolution u v ∧ StrongEvolution u v ∧
      ∀ t ≥ 0, InitialEnergy φ r (u t) (v t) := by
  have hw := hd.weighted
  have hs := hw.initial hφ hr
  obtain ⟨x,z,hm⟩ := globalModes hs (controlled hφ.1 hφ.2 hdiv hr hw)
  obtain ⟨u,v,he,hc⟩ := hm.realize hs
  have hu (t : ℝ) (ht : 0 ≤ t) (n : ℕ) := (hc t ht n).1
  have hv (t : ℝ) (ht : 0 ≤ t) (n : ℕ) := (hc t ht n).2
  obtain ⟨X,V,Q,P,hX,hV,hQ,hP,cX,cV,cQ,cP,dQ,dP⟩ := hm.strong (hw.moment hφ hr)
  refine ⟨u,v,?_,?_,he,?_,?_⟩
  · apply ae_of_coeff_eq (he 0 le_rfl).2.2.2.1 hd.1
    intro n
    exact mul_left_cancel₀ (freq_ne_zero n) ((hu 0 le_rfl n).trans (hm.at_zero n).1)
  · apply ae_of_coeff_eq (he 0 le_rfl).2.2.2.2.1 hd.2.1
    exact fun n => (hv 0 le_rfl n).trans (hm.at_zero n).2
  · refine ⟨X,V,Q,P,?_,?_,?_,?_,cX,cV,cQ,cP,dQ,?_⟩
    · intro t ht n
      simp only [hu t ht, hX t ht]
    · intro t ht n
      simp only [hv t ht, hV t ht]
    · intro t ht n
      simp only [hu t ht, hQ t ht]
    · intro t ht n
      simp only [hv t ht, hP t ht]
    · intro t ht
      simp only [hu t ht]
      exact dP t ht
  · intro t ht
    refine ⟨(he t ht).2.2.2.1,(he t ht).2.2.2.2.1,?_⟩
    apply (hw.propagate hm ht).congr
    intro n
    rw [← mul_pow,hu t ht,hv t ht]

/-- The known global direction, with the displacement and velocity
weighted by the third and first powers of frequency, respectively. -/
theorem global_of_divergent (hφ : IsWeight φ) (hdiv : ¬ FiniteWeight φ)
    (h : ∃ r : ℝ, 0 < r ∧ InitialEnergy φ r f g) : GlobalString f g := by
  obtain ⟨r,hr,hd⟩ := h
  obtain ⟨u,v,hf,hg,he,hs,_⟩ := global_weighted hφ hdiv hr hd
  exact ⟨u,v,hf,hg,he,hs⟩

end Kirchhoff.Weights
