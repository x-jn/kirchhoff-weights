module

public import Weights.InverseCut
public import Weights.InverseChart
public import Kirchhoff.Cascade.TrialEdgeData

@[expose] public section

/-!
# A single joint neighborhood for the entire signed family

The full closure of each set of visits is contained in the branch
domain by continuation. Thus the radii for the ideal map and every
retained transfer are independent of the node, the wait and the
length of the prefix. Every input is in the physical slot order.
-/

noncomputable section
namespace Kirchhoff.Weights.Inverse

open Modal Modal.Mark Cascade Cascade.Cut Cascade.UniformInverse Filter
open BoundedContinuousFunction
open scoped Topology ContDiff

section OneCut

open Cascade.ReturnResidual (Axis)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι} {b : Cut r k}
    {u : Axis r ≃ Axis k} {p : Base ι} {x : ℤ →ᵇ Coords r}

/-- The weights are not part of the compactness argument. -/
theorem shot_domains (hf : b.frame = CutFrame.transport u)
    (hin : ∀ i, visits p x i ⊆ b.source i) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ (n : ℤ) (s : Axis r → Bool) (α : ℝ),
      ShotDomain (visits p x (tag n)) R C (fun q => b.F q n)
        (rowTransfer b u (tag n)) (Profile.weight α s n) := by
  let f (i : Fin 3) (q : Base ι) (z : Coords r) := b.map i (q,z)
  let T (d : Fin 3 × Axis r) := rowTransfer b u d.1 d.2
  have hm : ∀ i, ∀ w ∈ visits p x i, ContDiffAt ℝ ∞ (Function.uncurry (f i)) w :=
    fun i _ hw => b.smooth_map (hin i hw)
  obtain ⟨R₁,C₁,hr,hc,h₁⟩ := joint_finite (compact_visits p x) hm
  obtain ⟨R₂,C₂,hr',_,h₂⟩ := joint_finite (f := T)
    (fun d => compact_visits p x d.1)
    (fun d _ hw => rowTransfer_smooth b u (hin d.1 hw) d.2)
  refine ⟨min R₁ R₂,max C₁ C₂,lt_min hr hr',lt_max_of_lt_left hc,fun n s α => ?_⟩
  exact ⟨(h₁ (tag n)).mono (min_le_left ..) (le_max_left ..),
    fun j => (h₂ (tag n,j)).mono (min_le_right ..) (le_max_right ..),
    rowTransfer_weight b u hf s α n⟩

end OneCut


section Signed

open Cascade.Trial.Active (Periods)
open Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors

variable {p : ℕ} [NeZero p] {σ : Type*} [Finite σ]
  {β E a f g D m v ρ R₀ μ : ℝ}
  {b : Values p} {τ : ℕ → σ} {c : Cuts p σ} {x : Points p σ}
  {z z' : Marks p σ} {ν B₀ H₀ : K p σ → ℝ}
  {U : ℕ → Cascade.PassiveRoute.Piece} {P Q : Periods (EdgeTypes.S (p := p) (σ := σ))}

theorem signed_domains
    (h : Family β E a f g D m v ρ R₀ μ b τ c x z z' ν B₀ H₀ U P Q) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ (k : K p σ) (n : ℤ) (α : ℝ),
      ShotDomain (visits (base β E a f g b k) (x k) (tag n)) R C
        (fun q => (c k).F q n) (rowTransfer (c k) (CutFrame.axis (phase k)) (tag n))
        (Profile.weight α (Wiring.external I k) n) := by
  choose r d hr _ hdom using fun k : K p σ =>
    shot_domains (u := CutFrame.axis (phase k)) (h.frame k) (h.continued k).inside
  have hs : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ k, R < r k :=
    eventually_all.mpr fun k => (gt_mem_nhds (hr k)).filter_mono nhdsWithin_le_nhds
  have hb : ∀ᶠ C in atTop, ∀ k, d k ≤ C :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨R,hR,h₁⟩ := (eventually_mem_nhdsWithin.and hs).exists
  obtain ⟨C,hC,h₂⟩ := ((eventually_gt_atTop 0).and hb).exists
  exact ⟨R,C,hR,hC,fun k n α =>
    (hdom k n (Wiring.external I k) α).mono (h₁ k).le (h₂ k)⟩

end Signed
end Kirchhoff.Weights.Inverse
