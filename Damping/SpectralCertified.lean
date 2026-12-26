module

public import Unified.FactorsOrdered

@[expose] public section

/-!
# The certified parameters available to the spectral construction

The waiting family is chosen before the width and the factor array.
Both the active inverse and the passive estimates in a selection
refer to that same array.
-/

noncomputable section
namespace Damping.Clusters

open Kirchhoff Kirchhoff.Slow Kirchhoff.Slow.Chain Kirchhoff.Slow.Chain.Pattern
open Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Certificate (allRows)
open Kirchhoff.Weights Kirchhoff.Weights.Coupled
open Kirchhoff.Weights.CutReference (MovingMarks Four ReferenceBox rates)
open Kirchhoff.Unified.Select
open Damping.Waits (Admissible)
open Set Filter Topology Metric

/-- The choices up to the offset, before fixing the exponential rate. -/
structure Certified (γ φ : ℝ → ℝ) where
  ε : ℝ
  eps : 0 < ε
  grows : 1 < dilation ε
  upper : dilation ε < 2
  D : Paired allRows ε
  M : Marks allRows ε D.endpoints
  P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T
  sign : M.e = Paired.stageSign allRows ε
  tests : NominalTests M P
  links : ∀ j, (P j).v = linkSign allRows ε j
  frame : ∀ j, (P j).b.frame = CutFrame.frame j
  m : MovingMarks (1/2000) (1001/2000) M.B M.V M.y M.T
  X : Four m P
  δ : ℝ
  J : ℝ
  room : ReferenceBox X δ J
  F : (M.B 0).Family
  r : ℝ
  C : ℝ
  d : ℝ
  D₀ : ℝ
  lo : ℝ
  hi : ℝ
  radius : 0 < r
  small : r < δ/2
  bound : 1 < C
  long : LongFamily M F (closedBall anchor r) (closedBall 1 r)
  matching : Matches M F m (closedBall anchor r) (closedBall 1 r)
  cuts : CutAssembly.Bounds P d D₀
  box : CutBox P M.V lo hi
  interval : Icc lo hi ⊆ closedBall 1 r
  A : ℝ
  cap : 1 ≤ A
  θ : ℝ
  positive : 0 < θ
  exponent : θ < 1
  monotone : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1)
  k : ℕ
  offset : 1 ≤ k
  shift : A ≤ (dilation ε) ^ (k-1)
  schedule : Admissible γ φ (dilation ε) A θ k
  windows : WindowBounds γ φ (dilation ε) 1 (18/5) lo hi A (max 1 ((1:ℝ) * lo / 2)⁻¹) k

namespace Certified

variable {γ φ : ℝ → ℝ} (s : Certified γ φ)

abbrev a := dilation s.ε
abbrev L := max 1 ((1:ℝ) * s.lo / 2)⁻¹

/-- The estimates keep the same periodic array after selecting the width. -/
def Selected (μ : ℝ) (K : ℕ) {p : ℕ} [NeZero p] (z : Param p) : Prop :=
  let b := factors z
  let Q := closedBall anchor s.r
  let R := reference s.F Q s.a z
  ChainChoice s.P s.X s.F Q s.lo s.hi μ K z ∧ R.Regular s.C ∧
    (∀ q : Q, ∀ j, let t := Profile.factors b j
      nativePeriod s.m s.P 0 false (q.val,rates s.a 1 (18/5) 0 t) = R.outOrbit j q ∧
      nativePeriod s.m s.P 3 true (q.val,rates s.a 1 (18/5) 3 t) = R.inOrbit j q) ∧
    CutAssembly.selectedFamily s.P s.M.B s.d s.D₀ μ b s.frame ∧
    Inverse.SignedEstimate s.P s.M.B b s.frame μ ∧
    ∀ D : ℝ, ∀ᶠ R : ℝ in atTop, ∀ w : Label → ℝ,
      (∀ i, |w i - R * Ω s.a 1 (18/5) b i| ≤ D) →
        ∀ j, actualQuad s.a 1 (18/5) w R j ∈ closedBall (1 : Profile.Quad) s.δ

theorem Selected.chosen {s : Certified γ φ} {μ : ℝ} {K p : ℕ} [NeZero p] {z : Param p}
    (hz : s.Selected μ K z) :
    Chosen (piecesOf s.P) s.a 1 (18/5) s.lo s.hi K z := hz.1.1

abbrev Width (Z ρ μ : ℝ) (K : ℕ) :=
  Damping.Transfer.Width s.a s.L⁻¹ (max s.A s.L) Z ρ s.θ (μ/4) K

def Available : Prop :=
  ∀ᶠ μ in 𝓝[>] (0:ℝ), 0 < μ ∧ μ < s.δ ∧
    ∀ Z ρ : ℝ, 0 < Z → ∀ᶠ K : ℕ in atTop,
      s.Width Z ρ μ K ∧ ∀ (p : ℕ) [NeZero p], 2*K+6 < p → ∃ z : Param p,
        s.Selected μ K z

set_option maxRecDepth 4096 in
theorem exists_available (hγ : RegularDamping γ) (hφ : Weight φ)
    (hfin : Converges γ φ) : ∃ s : Certified γ φ, s.Available := by
  obtain ⟨ε,he,ha,ha',D,M,P,hs,ht,hl,hf,m,X,δ,J,hJ,F,r,C,d,D₀,lo,hi,hr,hr',hC,
    hlong,hmatch,hcuts,hbox,hlo,A,hA,θ,hθ,hθ',hreg,k,hk,hshift,had,hwin,hchoice⟩ :=
      certified_width hγ hφ hfin
  exact ⟨⟨ε,he,ha,ha',D,M,P,hs,ht,hl,hf,m,X,δ,J,hJ,F,r,C,d,D₀,lo,hi,hr,hr',hC,
    hlong,hmatch,hcuts,hbox,hlo,A,hA,θ,hθ,hθ',hreg,k,hk,hshift,had,hwin⟩,hchoice⟩

end Certified
end Damping.Clusters
