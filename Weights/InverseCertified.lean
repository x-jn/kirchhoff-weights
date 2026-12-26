module

public import Weights.InverseFamily
public import Weights.InverseActive
public import Weights.FactorsResult
public import Weights.SlowConnections

@[expose] public section

/-!
# The localized inverse for one certified family of connections

The same detuning, continued cuts, marks and correlated factors enter
the passive directions and the active derivatives. The physical chart
for the common long period and the inverse hold simultaneously.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade Cascade.Factors Cascade.MarkTemplates
open Slow Slow.Chain Slow.Chain.Pattern
open Certificate (allRows)
open Filter Set
open scoped Topology

/-- Actual physical derivative tables on all finite prefixes. -/
def SignedEstimate {a f g β E : ℝ} {y : Key → Pair} {T : Key → ℝ}
    {p : ℕ} [NeZero p] (P : CutAssembly.System a f g β E y T)
    (B : Fin 4 → MarkTemplates.Return) (b : Values p)
    (hf : ∀ r, (P r).b.frame = CutFrame.frame r) (ν : ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (M : ℕ) (l r : Fin M → ℕ), (∀ e, n ≤ l e ∧ n ≤ r e) →
      BandEstimate (itinerary p (EdgeTypes.tags (EdgeTypes.signs P)) l r) EdgeTypes.I
        (EdgeTypes.derivatives P b hf) (EdgeTypes.periodTable β E a f g b y B false)
        (EdgeTypes.periodTable β E a f g b y B true) a (ν/4) κ C

set_option maxRecDepth 4096

/-- No externally supplied nonresonance, hyperbolicity, transversality,
choice of frequency factors or linear inverse is needed here. The
existential estimates concern the active matching system only. -/
theorem certified_active_inverse :
    ∃ B > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ε ∧ 1 < dilation ε ∧ dilation ε < 2 ∧
      ∃ D : Paired allRows ε, D.Accurate B ∧ HyperbolicLinks D ∧
      ∃ M : Marks allRows ε D.endpoints,
      ∃ N : (r : Fin 4) → CutAssembly.NominalEdge
        (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T r,
      ∃ P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T,
        M.e = Paired.stageSign allRows ε ∧
        (∀ r, (N r).v = linkSign allRows ε r) ∧
        CutAssembly.Extends P N ∧ NominalTests M P ∧
        ∃ hf : ∀ r, (P r).b.frame = CutFrame.frame r,
        ∃ (F : (M.B 0).Family) (Q : Set Coupled.Physical) (X : Set ℝ),
          Coupled.LongFamily M F Q X ∧
        ∃ d D₀ μ lo hi : ℝ, CutAssembly.Bounds P d D₀ ∧ 0 < μ ∧
          Coupled.CutBox P M.V lo hi ∧ Icc lo hi ⊆ X ∧

          ∀ K (p : ℕ) [NeZero p], 2*K+6 < p → ∃ z : Coupled.Param p,
            Coupled.Chosen (Coupled.piecesOf P) (dilation ε) 1 (18/5) lo hi K z ∧
            Function.Periodic (Coupled.χ z) p ∧
            PassiveRoute.Prepared (Coupled.itinerary P (Coupled.factors z)) K ∧
            (∀ q ∈ Q, ∀ j, (Coupled.longPeriod F q z j).curve =
              (Coupled.common F q (Real.exp (z none))).curve) ∧
            ∀ ν : ℝ, 0 < ν → ν ≤ μ →
              CutAssembly.selectedFamily P M.B d D₀ ν (Coupled.factors z) hf ∧
              SignedEstimate P M.B (Coupled.factors z) hf ν := by
  obtain ⟨B,hB,h⟩ := certified_connections_with_tests
  refine ⟨B,hB,?_⟩
  filter_upwards [h,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε he
  obtain ⟨hε₀,ha,_,D,hD,hl,M,N,P,heq,hn,hf,hP,hpass,_⟩ := hε
  have h₂ : dilation ε < 2 := by unfold dilation; nlinarith [he.2]
  have hF : ∀ r, (P r).b.frame = CutFrame.frame r :=
    fun r => by rw [(hP r).1,hf]
  obtain ⟨F,Q,X,hL⟩ := Coupled.long_family M
  obtain ⟨d,D₀,μ,lo,hi,hb,hμ,hbox,hx,hf'⟩ := active_box hF hpass hL.factors
  refine ⟨hε₀,ha,h₂,D,hD,hl,M,N,P,heq,hn,hP,hpass,hF,F,Q,X,hL,d,D₀,μ,lo,hi,
    hb,hμ,hbox,hx,?_⟩
  intro K p hp hsize
  obtain ⟨z,hz,hper,_,_,_,_,_,hprep,hcurve,_⟩ :=
    Coupled.frequency_lemma hbox hL hx hsize
  refine ⟨z,hz,hper,hprep,hcurve,?_⟩
  intro ν hν hle
  have hs := hf' K p z hz ν hν hle
  exact ⟨hs,signed_inverse ha.le hν hs⟩

end Kirchhoff.Weights.Inverse
