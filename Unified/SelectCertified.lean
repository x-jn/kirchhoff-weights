module

public import Unified.FactorsOrdered
public import Unified.SelectReady

@[expose] public section

/-!
# The certified choice for the extension of a fixed waiting family

One array gives the signed inverse, old-mode comparison and all
physical candidate selections. The forecast and the trial correction
may have arbitrary prescribed bounds before R₀ is chosen.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Slow Slow.Chain Slow.Chain.Pattern Cascade
open Certificate (allRows)
open Cascade.Factors Filter Topology Set Metric
open Weights Weights.Coupled
open Weights.CutReference (MovingMarks Four ReferenceBox rates)
open Damping (RegularDamping Weight Converges)
open Damping.Waits (Admissible)

set_option maxRecDepth 4096 in
theorem certified_selection {γ φ : ℝ → ℝ} (hγ : RegularDamping γ) (hφ : Weight φ)
    (hfin : Converges γ φ) :
    ∃ ε > (0 : ℝ), 1 < dilation ε ∧ dilation ε < 2 ∧
    ∃ D : Paired allRows ε, ∃ M : Marks allRows ε D.endpoints,
    ∃ P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T,
      M.e = Paired.stageSign allRows ε ∧ NominalTests M P ∧ (∀ j, (P j).v = linkSign allRows ε j) ∧
      ∃ hf : ∀ j, (P j).b.frame = CutFrame.frame j,
      ∃ m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T, ∃ X : Four m P,
      ∃ δ J : ℝ, ReferenceBox X δ J ∧
      ∃ F : (M.B 0).Family, ∃ r C d D₀ lo hi : ℝ,
        0 < r ∧ r < δ/2 ∧ 1 < C ∧
        LongFamily M F (closedBall anchor r) (closedBall 1 r) ∧
        Matches M F m (closedBall anchor r) (closedBall 1 r) ∧
        CutAssembly.Bounds P d D₀ ∧ CutBox P M.V lo hi ∧ Icc lo hi ⊆ closedBall 1 r ∧
        let a := dilation ε
        let L := max 1 ((1:ℝ) * lo / 2)⁻¹
        ∃ A : ℝ, 1 ≤ A ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
          MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1) ∧
          ∃ k : ℕ, 1 ≤ k ∧ A ≤ a ^ (k-1) ∧ Admissible γ φ a A θ k ∧
          WindowBounds γ φ a 1 (18/5) lo hi A L k ∧
          ∀ᶠ N : ℝ in atTop, a ≤ N ∧ Measured m a 1 (18/5) δ N ∧
          ∀ᶠ μ in 𝓝[>] (0:ℝ), 0 < μ ∧ μ < δ ∧
          ∀ Z ρ : ℝ, Real.exp 1 ≤ Z → N^2 ≤ Z → ∀ᶠ K : ℕ in atTop,
            Damping.Transfer.Width a L⁻¹ (max A L) Z ρ θ (μ/4) K ∧
            ∀ (p : ℕ) [NeZero p], 2*K+6 < p → ∃ z : Param p,
              let b := factors z
              let Q := closedBall anchor r
              let R := reference F Q a z
              ChainChoice P X F Q lo hi μ K z ∧ R.Regular C ∧
              Usable X K z γ φ A L Z N μ δ J k ∧
              (∀ q : Q, ∀ j, let t := Profile.factors b j
                nativePeriod m P 0 false (q.val,rates a 1 (18/5) 0 t) = R.outOrbit j q ∧
                nativePeriod m P 3 true (q.val,rates a 1 (18/5) 3 t) = R.inOrbit j q) ∧
              CutAssembly.selectedFamily P M.B d D₀ μ b hf ∧
              Inverse.SignedEstimate P M.B b hf μ ∧
              ∀ L : ℝ, ∀ᶠ c : ℝ in atTop, ∀ w : Label → ℝ,
                (∀ i, |w i - c * Ω a 1 (18/5) b i| ≤ L) →
                  ∀ j, actualQuad a 1 (18/5) w c j ∈ closedBall (1 : Profile.Quad) δ := by
  obtain ⟨ε,he,ha,h₂,D,M,P,heq,ht,hv,hf,m,X,δ,J,H,F,r,C,d,D₀,lo,hi,hr,hrδ,hC,hL,hM,
    hb,hbox,hx,A,hA,θ,hθ,hlt,hreg,k,hk,hshift,had,hw,hscale⟩ := certified_width hγ hφ hfin
  refine ⟨ε,he,ha,h₂,D,M,P,heq,ht,hv,hf,m,X,δ,J,H,F,r,C,d,D₀,lo,hi,hr,hrδ,hC,hL,hM,
    hb,hbox,hx,A,hA,θ,hθ,hlt,hreg,k,hk,hshift,had,hw,?_⟩
  have hpatch := H.toSectionRoom.toJointRoom
  have hhalf := hx.trans (closedBall_subset_closedBall hrδ.le)
  have hj := measured hpatch (zero_lt_one.trans ha) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop (dilation ε),hj] with N hN hm
  refine ⟨hN,hm,?_⟩
  filter_upwards [hscale] with μ hμ
  obtain ⟨hμ,hδ,hchoice⟩ := hμ
  refine ⟨hμ,hδ,?_⟩
  intro Z ρ hZ hNZ
  filter_upwards [hchoice Z ρ ((Real.exp_pos 1).trans_le hZ)] with K hK
  refine ⟨hK.1,?_⟩
  intro p hp hsize
  obtain ⟨z,hz,hR,hj,hI,hS,hq⟩ := hK.2 p hsize
  exact ⟨z,hz,hR,hz.usable hpatch.toRoom hhalf hμ hA hm hZ hN hNZ hK.1 had hw,
    hj,hI,hS,hq⟩

end Kirchhoff.Unified.Select
