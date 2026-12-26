module

public import Damping.Spectral
public import Damping.SpectralReal
public import Damping.DirectSumRoot
public import Damping.DirectSumRootUnique

@[expose] public section

/-!
# The intrinsic nonnegative square root of a real operator

Starting with an unbounded nonnegative self-adjoint operator, the
multiplication construction proves existence, and the bounded-transform
argument proves uniqueness. The resulting operator is independent of all
choices of cyclic vectors, measures and representatives.
-/
noncomputable section
open MeasureTheory Kirchhoff.Weights
open scoped InnerProductSpace
namespace Damping.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H →ₗ.[ℝ] H}

theorem existsUnique_operatorSqrt (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) :
    ∃! B : H →ₗ.[ℝ] H, IsSelfAdjoint B ∧ OperatorNonnegative B ∧ GraphSquare B A := by
  obtain ⟨s, μ, _, U, h⟩ := representation_grid hA (nonnegative_iff.mpr hn)
  obtain ⟨hB,hp,hs,_⟩ := h.sqrt_spectrum
  exact ⟨root U (grid s), ⟨hB,hp,hs⟩, fun _ hc =>
    hc.2.2.unique hs hA hc.1 hc.2.1 hB hp⟩

/-- The canonical square root, specified independently of any coordinates. -/
def operatorSqrt (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) : H →ₗ.[ℝ] H :=
  (existsUnique_operatorSqrt hA hn).exists.choose

theorem operatorSqrt_spec (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) :
    IsSelfAdjoint (operatorSqrt hA hn) ∧ OperatorNonnegative (operatorSqrt hA hn) ∧
      GraphSquare (operatorSqrt hA hn) A :=
  (existsUnique_operatorSqrt hA hn).exists.choose_spec

theorem operatorSqrt_spectrum (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) :
    operatorSpectrum (operatorSqrt hA hn) = frequencySpectrum A := by
  obtain ⟨hB,hp,hs⟩ := operatorSqrt_spec hA hn
  exact hs.spectrum hB hp hA

theorem operatorSqrt_form (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    {x z y u v : H} (hx : (x,z) ∈ A.graph)
    (hu : (x,u) ∈ (operatorSqrt hA hn).graph)
    (hv : (y,v) ∈ (operatorSqrt hA hn).graph) :
    ⟪z, y⟫_ℝ = ⟪u, v⟫_ℝ := by
  obtain ⟨hB,_,hs⟩ := operatorSqrt_spec hA hn
  exact hs.form hB hx hu hv

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ}

theorem Represents.operatorSqrt_eq (h : Represents A U ω)
    (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) :
    operatorSqrt hA hn = root U ω := by
  obtain ⟨hB,hp,hs,_⟩ := h.sqrt_spectrum
  exact (existsUnique_operatorSqrt hA hn).unique (operatorSqrt_spec hA hn) ⟨hB,hp,hs⟩

theorem Represents.operatorSqrt_graph (h : Represents A U ω)
    (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) (x z : H) :
    (x,z) ∈ (operatorSqrt hA hn).graph ↔ Multiplies U ω x z := by
  rw [h.operatorSqrt_eq hA hn, root_graph_iff]

theorem Represents.operatorSqrt_domain (h : Represents A U ω)
    (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) (x : H) :
    x ∈ (operatorSqrt hA hn).domain ↔ InPower U ω (1/2) x := by
  rw [h.operatorSqrt_eq hA hn, root_domain_iff]

end Damping.Spectral
