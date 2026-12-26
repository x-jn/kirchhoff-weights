module

public import Weights.DomainForms
public import Weights.BoundaryRegularModelGraphNorm
public import Damping.DirectSumRoot
public import Damping.Spectral
public import Damping.SpectralReal

@[expose] public section

/-!
# The graph of the square root as a Hilbert form space
-/

noncomputable section

namespace Kirchhoff.Weights.ClosedForm

open Damping ContinuousLinearMap Function
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E →ₗ.[ℝ] E} (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)

abbrev HalfSpace := ↥(powerGraph hA hn (show (0:ℝ) ≤ 1/2 by norm_num))

def inclusionHalf : HalfSpace hA hn →L[ℝ] E :=
  (WithLp.fstL 2 ℝ E E).comp (powerGraph hA hn (show (0:ℝ) ≤ 1/2 by norm_num)).subtypeL

theorem half_graph (v : HalfSpace hA hn) :
    HasSpectralPower hA hn (1/2) v.val.fst v.val.snd :=
  (mem_powerGraph (hA := hA) (hn := hn) (show (0:ℝ) ≤ 1/2 by norm_num) _).mp v.property

theorem inclusionHalf_injective : Injective (inclusionHalf hA hn) := by
  intro u v he
  change u.val.fst = v.val.fst at he
  have hu := half_graph hA hn u
  rw [he] at hu
  exact Subtype.ext ((WithLp.ext_iff 2).mpr (Prod.ext he (hu.unique (half_graph hA hn v))))

theorem half_form {x z : E} (hx : (x,z) ∈ A.graph) :
    ∃ u : HalfSpace hA hn, u.val.fst = x ∧
      ∀ v : HalfSpace hA hn, ⟪u.val.snd,v.val.snd⟫ = ⟪z,v.val.fst⟫ := by
  obtain ⟨_,_,_,U,ω,hU⟩ := Spectral.exists_representation hA (Spectral.nonnegative_iff.mpr hn)
  let B := Spectral.root U ω
  have hi : ∀ x y, HasSpectralPower hA hn (1/2) x y ↔ (x,y) ∈ B.graph := by
    intro a b
    simpa only [show (2 : ℝ) * (1/2) = 1 by norm_num,Real.rpow_one] using
      hasSpectralPower_iff_root_graph hA hn hU (1/2) a b
  obtain ⟨hB,_,hs,_⟩ := hU.sqrt_spectrum
  obtain ⟨y,hy,hz⟩ := (hs x z).mp hx
  refine ⟨⟨WithLp.toLp 2 (x,y),(mem_powerGraph (hA := hA) (hn := hn) (show (0:ℝ) ≤ 1/2 by norm_num) _).mpr ((hi _ _).mpr hy)⟩,rfl,?_⟩
  intro v
  change ⟪y,v.val.snd⟫ = ⟪z,v.val.fst⟫
  have hv := (hi _ _).mp (half_graph hA hn v)
  have hs' := LinearPMap.adjoint_isFormalAdjoint hB.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hB] at hs'
  obtain ⟨i,hi,hi'⟩ := B.mem_graph_iff.mp hz
  obtain ⟨j,hj,hj'⟩ := B.mem_graph_iff.mp hv
  rw [← show (i : E) = y from hi, ← show B i = z from hi',
    ← show (j : E) = v.val.fst from hj, ← show B j = v.val.snd from hj']
  exact (hs' i j).symm

theorem inverse_half {x z : E} (hx : (x,z) ∈ A.graph) :
    inverse (inclusionHalf hA hn) (z+x) = x := by
  obtain ⟨u,hu,hv⟩ := half_form hA hn hx
  have he : adjoint (inclusionHalf hA hn) (z+x) = u := by
    apply ext_inner_right ℝ
    intro v
    rw [adjoint_inner_left,inner_add_left]
    change ⟪z,v.val.fst⟫ + ⟪x,v.val.fst⟫ =
      ⟪u.val.fst,v.val.fst⟫ + ⟪u.val.snd,v.val.snd⟫
    rw [hu,hv,add_comm]
  change inclusionHalf hA hn (adjoint (inclusionHalf hA hn) (z+x)) = x
  rw [he]
  exact hu

theorem shifted_inverse_half : inverse (inclusionHalf hA hn) = shiftedInverse hA hn := by
  ext y
  have h := inverse_half hA hn ((shiftedInverse_spec hA hn).right y)
  rwa [neg_one_smul,← sub_eq_add_neg,sub_add_cancel] at h

end Kirchhoff.Weights.ClosedForm
