module

public import Damping.GlobalGraphData
public import Damping.SpectralModel

@[expose] public section

/-!
# Domains of the operators in the multiplication representation
-/

noncomputable section
open Set MeasureTheory Filter
namespace Damping.Spectral

variable {𝕜 H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [MeasurableSpace Y] {ν : Measure Y}
    {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {ω w : Y → ℝ} {x z z' : H}
    {A : H →ₗ.[𝕜] H} {q : ℝ}

theorem Multiplies.unique (h : Multiplies U w x z) (h' : Multiplies U w x z') : z = z' := by
  apply U.injective
  refine Lp.ext ?_
  filter_upwards [h, h'] with y hy hy'
  exact hy.trans hy'.symm

theorem inDom_iff_memLp :
    InDom U w x ↔ MemLp (fun y => w y • U x y) 2 ν := by
  constructor
  · rintro ⟨z,hz⟩
    exact MemLp.ae_eq (f := ⇑(U z)) hz (Lp.memLp (U z))
  · intro h
    refine ⟨U.symm (h.toLp _), ?_⟩
    unfold Multiplies
    rw [U.apply_symm_apply]
    exact h.coeFn_toLp

theorem inPower_iff_memLp :
    InPower U ω q x ↔ MemLp (fun y => (ω y ^ (2*q)) • U x y) 2 ν :=
  inDom_iff_memLp

/-- The representation reproduces the graph of the original operator
at power one, with equality of domains. -/
theorem Represents.graph_one (hA : Represents A U ω) :
    (x,z) ∈ A.graph ↔ Multiplies U (fun y => ω y ^ (2 * (1 : ℝ))) x z := by
  simpa only [Multiplies, mul_one, Real.rpow_two] using hA.2.2 x z

/-- The precise powers of both components in the local solution space. -/
theorem Represents.domain_iff (hA : Represents A U ω) :
    Local.InDomain ν ω (U x) (U z) ↔ InPower U ω (3/4) x ∧ InPower U ω (1/4) z := by
  rw [Local.inDomain_iff_powers hA.1 hA.2.1, inPower_iff_memLp, inPower_iff_memLp]
  exact ⟨fun h => h.2.2, fun h => ⟨Lp.memLp _, Lp.memLp _, h⟩⟩

end Damping.Spectral
