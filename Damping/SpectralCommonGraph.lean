module

public import Damping.SpectralCommonEquation
public import Weights.BoundaryRegularModelGraphNorm

@[expose] public section

/-!
# The trajectory and its two derivatives in each Hilbert graph

The velocity and acceleration below are genuine derivatives in the
closed graph space. The coordinate inclusion identifies the elastic
and dissipative terms with those of the original equation.
-/

noncomputable section
namespace Damping.Spectral.CommonOutcome

open MeasureTheory Set Filter
open Kirchhoff.Weights
open scoped InnerProductSpace ContDiff Topology

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ} {hA : IsSelfAdjoint A} {hn : Nonnegative A}
    {T ε q : ℝ} {P Q L D : ℝ → H}

private theorem power_inj (hq : 0 ≤ q)
    {x y : powerGraph hA (nonnegative_iff.mp hn) hq} (he : x.val.fst = y.val.fst) :
    x = y := by
  have hx := (mem_powerGraph hq _).mp x.property
  rw [he] at hx
  exact Subtype.ext ((WithLp.ext_iff 2).mpr
    (Prod.ext he (hx.unique ((mem_powerGraph hq _).mp y.property))))

variable (h : CommonOutcome hA hn γ φ ε T P Q L D)
include h

private theorem elastic_smooth {R : ℝ → H} (hr : ContDiffOn ℝ ∞ R (Ico 0 T))
    (he : ∀ t ∈ Ico 0 T, (P t,R t) ∈ A.graph) :
    SmoothSpectralCurve hA (nonnegative_iff.mp hn) (Ico 0 T) R := by
  obtain ⟨_,_,_,_,hm,_⟩ := h.model
  refine ⟨hr,?_⟩
  intro a ha
  obtain ⟨Z,hs,hZ⟩ := hm.powers.1.2 (a+1) (add_nonneg ha zero_le_one)
  refine ⟨Z,hs,fun t ht => ?_⟩
  rw [hasSpectralPower_iff_model hA (nonnegative_iff.mp hn) hm.representation]
  filter_upwards [hZ t ht,(hm.representation.2.2 _ _).mp (he t ht)] with y hy hz
  rw [hy,hz,show 2*(a+1) = 2*a+2 by ring,
    Real.rpow_add_of_nonneg (hm.representation.2.1 y) (mul_nonneg zero_le_two ha) zero_le_two,
    Real.rpow_two,mul_smul]

theorem graph_equation (hq : 0 ≤ q) :
    ∃ X V R W Z : ℝ → powerGraph hA (nonnegative_iff.mp hn) hq,
      ContDiffOn ℝ ∞ X (Ico 0 T) ∧ ContDiffOn ℝ ∞ V (Ico 0 T) ∧
      ContDiffOn ℝ ∞ R (Ico 0 T) ∧ ContDiffOn ℝ ∞ W (Ico 0 T) ∧
      ContDiffOn ℝ ∞ Z (Ico 0 T) ∧
      ∀ t ∈ Ico 0 T, (X t).val.fst = P t ∧ (V t).val.fst = Q t ∧
        (P t,(R t).val.fst) ∈ A.graph ∧ (W t).val.fst = D t ∧
        HasDerivWithinAt X (V t) (Ico 0 T) t ∧ HasDerivWithinAt V (Z t) (Ico 0 T) t ∧
        Z t + (2:ℝ) • W t + (1 + ‖L t‖^2) • R t = 0 := by
  obtain ⟨R₀,Z₀,hR₀,_,he⟩ := h.equation
  obtain ⟨_,_,_,_,hp,hv,_⟩ := h.intrinsic
  obtain ⟨X,hX,hx⟩ := hp.graph hq
  obtain ⟨V,hV,hv'⟩ := hv.graph hq
  obtain ⟨R,hR,hr⟩ := (h.elastic_smooth hR₀ (fun t ht => (he t ht).2.2.1)).graph hq
  have hI := uniqueDiffOn_Ico (0:ℝ) T
  have hd := (contDiffOn_infty_iff_derivWithin hI).mp hV
  let c := fun t => 1 + ‖L t‖^2
  let Z := derivWithin V (Ico 0 T)
  let W := fun t => (-(1/2):ℝ) • (Z t + c t • R t)
  let F := (WithLp.fstL 2 ℝ H H).comp (powerGraph hA (nonnegative_iff.mp hn) hq).subtypeL
  have hc : ContDiffOn ℝ ∞ c (Ico 0 T) := contDiffOn_const.add (h.smooth.norm_sq ℝ)
  have hw : ContDiffOn ℝ ∞ W (Ico 0 T) := by
    change ContDiffOn ℝ ∞ (fun t => (-(1/2):ℝ) • (derivWithin V (Ico 0 T) t + c t • R t)) _
    have hs : ContDiffOn ℝ ∞ (fun _ : ℝ => (-(1/2):ℝ)) (Ico 0 T) := contDiffOn_const
    exact hs.smul (hd.2.add (hc.smul hR))
  refine ⟨X,V,R,W,Z,hX,hV,hR,hw,hd.2,?_⟩
  intro t ht
  obtain ⟨hdP,hdQ,hg,heq⟩ := he t ht
  have dx := (hX.differentiableOn (by simp) t ht).hasDerivWithinAt
  have dv := (hd.1 t ht).hasDerivWithinAt
  have h₁ : HasDerivWithinAt P (F (derivWithin X (Ico 0 T) t)) (Ico 0 T) t :=
    (F.hasFDerivAt.comp_hasDerivWithinAt t dx).congr_of_mem hx.symm ht
  have h₂ : HasDerivWithinAt Q (F (Z t)) (Ico 0 T) t :=
    (F.hasFDerivAt.comp_hasDerivWithinAt t dv).congr_of_mem hv'.symm ht
  have hv₁ : F (derivWithin X (Ico 0 T) t) = F (V t) :=
    (h₁.derivWithin (hI t ht)).symm.trans ((hdP.derivWithin (hI t ht)).trans (hv' ht).symm)
  have hv₂ : F (Z t) = Z₀ t :=
    (h₂.derivWithin (hI t ht)).symm.trans (hdQ.derivWithin (hI t ht))
  have hr' : F (R t) = R₀ t := hr ht
  refine ⟨hx ht,hv' ht,?_,?_,dx.congr_deriv (power_inj (hn := hn) hq hv₁),dv,?_⟩
  · change (P t,F (R t)) ∈ A.graph
    rwa [hr']
  · change F ((-(1/2):ℝ) • (Z t + c t • R t)) = D t
    rw [map_smul,map_add,map_smul,hv₂,hr']
    have hz : Z₀ t = -(c t • R₀ t) - (2:ℝ) • D t :=
      eq_sub_iff_add_eq.mpr (eq_neg_of_add_eq_zero_left heq)
    rw [hz]
    module
  unfold W c
  module

end Damping.Spectral.CommonOutcome
