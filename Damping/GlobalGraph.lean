module

public import Damping.Global
public import Damping.GlobalGraphLift
public import Damping.DiniDomain

@[expose] public section

/-!
# Global evolution and decay in a Hilbert space

The multiplication representation may be arbitrary. Both the modal
bound and its common exceptional set refer to representatives of the
same H-valued solution that satisfies physical uniqueness.
-/

noncomputable section

open Set MeasureTheory Filter

namespace Damping.Spectral

variable {𝕜 H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [MeasurableSpace Y] {ν : Measure Y} {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν}
    {A : H →ₗ.[𝕜] H} {ω g : Y → ℝ} {p q : H} {m γ δ φ : ℝ → ℝ}

/-- Uniqueness concerns the common forward part of every time interval. -/
def UniqueEvolution (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ω g : Y → ℝ) (m : ℝ → ℝ)
    (p q : H) (P Q : ℝ → H) : Prop :=
  Evolution U ω g m (Ici 0) p q P Q ∧
    ∀ J : Set ℝ, J.OrdConnected → ∀ R S, Evolution U ω g m J p q R S →
      ∀ t ∈ J, 0 ≤ t → P t = R t ∧ Q t = S t

theorem solvable_iff_uniqueEvolution :
    Solvable U ω g m p q ↔ ∃ P Q, UniqueEvolution U ω g m p q P Q :=
  Iff.rfl

/-- The time-uniform pointwise estimate on spectral representatives. -/
def ModalEstimate (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (ω g : Y → ℝ) (m : ℝ → ℝ)
    (p q : H) (P Q : ℝ → H) : Prop :=
  ∃ u v, Local.IsSolution ν ω g m (Ici 0) 0 (U p) (U q) u v ∧
    (∀ t ≥ 0, ⇑(U (P t)) =ᵐ[ν] u t ∧ ⇑(U (Q t)) =ᵐ[ν] v t) ∧
    Decay ν ω g (U p) (U q) u v

/-- Lift with explicit coordinates for subsequent regularity statements. -/
theorem Represents.lift_coordinates (hU : Represents A U ω) {u v : ℝ → Y → 𝕜}
    (hs : Local.IsSolution ν ω g m (Ici 0) 0 (U p) (U q) u v)
    (hu : ∀ J : Set ℝ, J.OrdConnected → ∀ w z,
      Local.IsSolution ν ω g m J 0 (U p) (U q) w z →
      ∀ᵐ y ∂ν, ∀ t ∈ J, 0 ≤ t → u t y = w t y ∧ v t y = z t y) :
    ∃ P Q, UniqueEvolution U ω g m p q P Q ∧
      ∀ t ≥ 0, ⇑(U (P t)) =ᵐ[ν] u t ∧ ⇑(U (Q t)) =ᵐ[ν] v t := by
  obtain ⟨P,Q,hPQ⟩ := solvable_iff_uniqueEvolution.mp (hU.lift_unique ⟨u,v,hs,hu⟩)
  refine ⟨P,Q,hPQ,?_⟩
  obtain ⟨f,h,hfh,hcoord⟩ := hPQ.1.modal
  have he := hu _ ordConnected_Ici f h hfh
  intro t ht
  obtain ⟨hP,hQ⟩ := hcoord t ht
  exact ⟨hP.trans (he.mono fun _ hy => (hy t ht ht).1.symm),
    hQ.trans (he.mono fun _ hy => (hy t ht ht).2.symm)⟩

/-- The global theorem with a represented operator. Membership in the
underlying Hilbert space plus the weighted high-frequency moment already
imply membership in both fractional domains. -/
theorem Represents.global_of_stieltjes (hU : Represents A U ω)
    (hγ : Measurable (fun x : Ici (0 : ℝ) => γ x)) (hg : ∀ x ≥ 0, 0 ≤ γ x)
    (hG : ∃ G : ℝ, 0 ≤ G ∧ ∀ x ≥ 0, γ x ≤ G * (1+x))
    (hδ : Weight δ) (hcδ : ContinuousOn δ (Ici 1)) (hdom : ∀ x ≥ 1, δ x ≤ γ x)
    (hφ : Weight φ) (hcφ : ContinuousOn φ (Ici 1))
    (hdiv : Osgood.stieltjesIntegral δ (W := fun x => φ x + δ x)
      (hφ.1.add hδ.1) (hcφ.add hcδ) = ⊤)
    (hLaw : KirchhoffLaw m) (hdata : HasData ν ω φ (U p) (U q)) :
    ∃ P Q, UniqueEvolution U ω (γ ∘ ω) m p q P Q ∧
      ((∀ᵐ y ∂ν, 1 ≤ ω y) → (∃ η > (0 : ℝ), ∀ x ≥ 1, η ≤ δ x) →
        ModalEstimate U ω (γ ∘ ω) m p q P Q) := by
  have hd := Dini.domain_of_data hU.1 hU.2.1 (Lp.memLp _) (Lp.memLp _) hφ.2 hdata
  obtain ⟨u,v,hs,hu,hdec⟩ := Damping.global_of_stieltjes hγ hg hG hδ hcδ hdom hφ hcφ
    hdiv hLaw hU.1 hU.2.1 hd hdata
  obtain ⟨P,Q,hPQ,hcoord⟩ := hU.lift_coordinates hs hu
  exact ⟨P,Q,hPQ,fun hgap hfloor => ⟨u,v,hs,hcoord,hdec hgap hfloor⟩⟩

end Damping.Spectral
