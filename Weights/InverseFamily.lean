module

public import Weights.FactorsChain
public import Kirchhoff.Analysis.GenerationBlowup

@[expose] public section

/-!
# The marked inverse data for the correlated frequency choice

First restrict the common neighborhood using the spectral margin of
the very same four cuts as the extra passive tests. All subsequent
factor choices in this neighborhood have the signed variational
profiles used by the inverse. The width and the repetition period
can be chosen later. The common rate can be decreased after doing so.

The compact spectral neighborhood and realization lemmas are from
Kirchhoff.Cascade.FourMargins and FarFamily by Jianuo Xu,
x-jn/kirchhoff-gevrey at ce2beb3e420baa4b9fc26f1520cacfe27ef0c743.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade Cascade.Factors Cascade.MarkTemplates
open Slow Slow.Chain Slow.Chain.Pattern Certificate.Symbolic
open Filter Set
open scoped Topology

theorem narrow_domain {a f g β E d D ν μ : ℝ} {y : Key → Pair} {T : Key → ℝ}
    {P : CutAssembly.System a f g β E y T} {B : Fin 4 → MarkTemplates.Return}
    (hν : ν ≤ μ) : CutAssembly.domain P B d D μ ⊆ CutAssembly.domain P B d D ν := by
  intro e he
  refine ⟨he.1,fun s => ?_⟩
  obtain ⟨hb,hg,hm⟩ := he.2 s
  exact ⟨hb,fun i => ⟨(Real.exp_le_exp.mpr hν).trans (hg i).1,
    (hg i).2.trans (Real.exp_le_exp.mpr (neg_le_neg hν))⟩,
    fun i u => hν.trans (hm i u)⟩

variable {w : AllRows} {ε : ℝ} {D : Paired w ε}
    {M : Marks w ε D.endpoints}
    {P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T}

/-- The factor box supplies the actual marked returns for every
permitted correlated array. X may be the neighborhood used for the
old-mode mean identity, or any smaller neighborhood of one. -/
theorem active_box (hframe : ∀ r, (P r).b.frame = CutFrame.frame r)
    (h : NominalTests M P) {X : Set ℝ} (hX : X ∈ 𝓝 (1:ℝ)) :
    ∃ d D₀ μ lo hi : ℝ, CutAssembly.Bounds P d D₀ ∧ 0 < μ ∧
      Coupled.CutBox P M.V lo hi ∧ Icc lo hi ⊆ X ∧
      ∀ K p : ℕ, ∀ [NeZero p], ∀ z : Coupled.Param p,
        Coupled.Chosen (Coupled.piecesOf P) (dilation ε) 1 (18/5) lo hi K z →
        ∀ ν : ℝ, 0 < ν → ν ≤ μ →
          CutAssembly.selectedFamily P M.B d D₀ ν (Coupled.factors z) hframe := by

  have ha := zero_lt_one.trans D.choices.grows
  obtain ⟨d,D₀,hb⟩ := CutAssembly.bounds P
  obtain ⟨W,hw,_,_,hm⟩ := CutAssembly.spectral_neighborhood P ha M.near M.isOpen
    M.continuous (fun k hk => (M.returnsOn.branch k hk).1)
    D.choices.endpoint_nonzero (M.endpoint_block D)
  obtain ⟨μ,hμ,hμ',hdom⟩ := hb.domain_near (B := M.B) hw hm
  obtain ⟨l,u,_,hl,hu,S,_,hs,hkeys,hbox⟩ :=
    compact_box ha 1 (18/5) hdom M.near
  obtain ⟨_,_,lo,hi,_,B,hsub,_⟩ := Coupled.chain_factors h (inter_mem hX (Ioo_mem_nhds hl hu))
  refine ⟨d,D₀,μ,lo,hi,hb,hμ,B,hsub.trans inter_subset_left,?_⟩
  intro K p hp z hz ν _ hν
  have hmem : Coupled.factors z ∈ box l u :=
    fun i => (hsub (Ioo_subset_Icc_self (hz.box_mem i))).2
  have hphys := (B.physical hz M.pos M.section_mem M.returns).1
  exact M.returnsOn.realize hframe ha (fun r => hν.trans (hμ' r))
    (hs.trans (narrow_domain hν)) (hbox p _ hmem) hkeys hphys

end Kirchhoff.Weights.Inverse
