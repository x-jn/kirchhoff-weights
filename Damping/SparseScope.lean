module

public import Damping.SparseBudget
public import Damping.TransferReserves
public import Unified.TrialSystem

@[expose] public section

/-!
# Uniform bounds for signed samples

The active estimates and the old-mode clock hold at once after the
tolerance is chosen. The chart constant and period constant have
already been fixed at this stage.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.EdgeTypes Kirchhoff.Cascade.Factors
open Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference (MovingMarks Four)
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap
open Damping.Transfer.Modal (Calibrated Tiny)
open Metric Filter Set
open scoped Topology

variable {p M K W : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E δ R A L C T J N Y₁ μ ν D Λ κₜ H₀ B₀ κ G d : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {v : Key → MarkTemplates.Pair} {d₀ : Key → ℝ}
    {n : MovingMarks β E B V v d₀} {P : CutAssembly.System a f g β E v d₀}
    {X : Four n P} {b : Values p} {frame : ∀ j, (P j).b.frame = CutFrame.frame j}
    {q : Passive.Constants} {U : ℕ → ℝ}

theorem regular_of_system
    (hdata : TrialData X b frame R μ A T ν D C L Λ κₜ H₀ B₀ κ q K W U c.short c.long)
    (htag : c.tag = tags (signs P)) (hp : Allowed c.short c.long W c.out) :
    Regular (signedTable c.m b X frame) I (μ/4) L (closedBall (β,E) ν) ∧
    ExternalSize (signedTable c.m b X frame) I μ L (closedBall (β,E) ν) := by
  cases c with
  | mk tag S H out =>
    change tag = _ at htag
    subst tag
    have h := hdata.stages out hp M
    exact ⟨h.1,h.2.1⟩

theorem calibrated_budgets (hcal : Calibrated X δ L G T J)
    (hc : Transfer.Constants G T (G⁻¹*δ/2) J Y₁ N) (hμ : 0 < μ) (hd : 0 < d) :
    (∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ δ ∧ J * r ≤ d/4) ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ∈ Icc (0 : ℝ) 1 ∧ G*ε ≤ 1 ∧
      Arcs.boost G T * (Arcs.ceiling G * ε) ≤ 1 ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ Tiny G T J (G⁻¹*δ/2) δ d t ∧
        ∀ {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}, Family a 𝒰 𝒮 ℋ →
        ∀ B : ℝ, ∀ W : ℕ, ∀ᶠ R : ℝ in atTop,
          Transfer.Budget a R (μ/4) B G T (G⁻¹*δ/2) J Y₁ N (Real.exp (-δ)) t
            (𝒰 R) (𝒮 R) (ℋ R) W ∧ FourthBound a R (μ/4) ε (𝒮 R) := by
  constructor
  · have hj := zero_lt_one.trans_le hcal.one
    have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ d/4/J :=
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by positivity))
    filter_upwards [(hcal.gates hd).1,hs] with r hr hs
    exact ⟨hr.1,hr.2.1,(le_div_iff₀' hj).mp hs⟩
  obtain ⟨ε,hε,h₁,h₂,h₃⟩ := Transfer.Modal.initial_size (T := T) hc.one
  refine ⟨ε,hε,⟨hε.le,h₁⟩,h₂,h₃,?_⟩
  filter_upwards [fixed_budgets (a := a) hc,(hcal.gates hd).2] with t ht hgate
  refine ⟨ht.1,hgate,?_⟩
  intro 𝒰 𝒮 ℋ h B W
  have hα : 0 < μ/4 := by positivity
  exact (ht.2 h _ hα B _ W).and (eventually_fourth h hα hε)

end Damping.Sparse
