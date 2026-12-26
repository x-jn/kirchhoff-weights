module

public import Weights.DomainFormula
public import Weights.DomainPointwise

/-!
# Joint interior smoothness for the two Euclidean Laplacians

The result allows any set of times, including a half-open interval.
The same representative works to every order. Each finite order only
requires finitely many powers of the actual Laplacian.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains

open MeasureTheory Set Filter Metric Radial
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {b : Boundary} {J : Set ℝ}

/-- Smoothness of a canonical representative. The time variable may take
values on a non-open set, including an initial endpoint. -/
theorem representative_smooth (ho : IsOpen Ω) (u : ℕ → ℝ → H Ω)
    (hgraph : ∀ j, ∀ t ∈ J, (u j t, u (j+1) t) ∈ (laplacian Ω b).graph)
    (hsmooth : ∀ j, ContDiffOn ℝ ∞ (u j) J) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space d => representative (u 0 p.1) p.2) (J ×ˢ Ω) := by
  intro p hp
  rw [contDiffWithinAt_infty]
  intro k
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp.2)
  let R := ε / 3
  let n := k + d
  have hR : 0 < R := by unfold R; positivity
  have hn : k + d < 2*n+1 := by unfold n; omega
  have hu (j : ℕ) : ContDiffOn ℝ k (fun q : ℝ × Space d => u j q.1) (J ×ˢ Ω) :=
    ((hsmooth j).of_le (by simp : (k : ℕ∞ω) ≤ ∞)).comp contDiffOn_fst (fun _ h => h.1)
  have hf := contDiffOn_formula hu contDiffOn_snd hn hR
  refine (hf p hp).congr_of_eventuallyEq_of_mem ?_ hp
  have hnear : ∀ᶠ q : ℝ × Space d in 𝓝 p, q.2 ∈ ball p.2 R :=
    continuousAt_snd.eventually (ball_mem_nhds _ hR)
  filter_upwards [eventually_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds]
    with q hq hclose
  refine representative_eq_formula ho (u := fun j => u j q.1)
    (fun j => hgraph j _ hq.1) (n := n) (by omega) hR ?_
  refine (closedBall_subset_closedBall' ?_).trans hball
  have hdist := mem_ball.mp hclose
  unfold R at *
  linarith

theorem representative_shift (ho : IsOpen Ω) (u : ℕ → ℝ → H Ω)
    (hgraph : ∀ k, ∀ t ∈ J, (u k t, u (k+1) t) ∈ (laplacian Ω b).graph)
    (hsmooth : ∀ k, ContDiffOn ℝ ∞ (u k) J) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space d => representative (u k p.1) p.2) (J ×ˢ Ω) := by
  have hg (j : ℕ) (t : ℝ) (ht : t ∈ J) :
      (u (k+j) t, u (k+(j+1)) t) ∈ (laplacian Ω b).graph := by
    rw [← Nat.add_assoc]
    exact hgraph _ _ ht
  exact representative_smooth (J := J) ho (fun j => u (k+j)) (b := b) hg
    (fun j => hsmooth (k+j))

theorem smooth_slice {f : ℝ × Space d → ℝ} (hs : ContDiffOn ℝ ∞ f (J ×ˢ Ω))
    {t : ℝ} (ht : t ∈ J) : ContDiffOn ℝ ∞ (fun y => f (t,y)) Ω :=
  hs.comp (s := Ω) (f := fun y => (t,y)) (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hy => ⟨ht,hy⟩)

/-- Pointwise realization of every successive power of the Dirichlet or
variational Neumann Laplacian throughout the interior. -/
theorem smooth_interior (ho : IsOpen Ω) (u : ℕ → ℝ → H Ω)
    (hgraph : ∀ k, ∀ t ∈ J, (u k t, u (k+1) t) ∈ (laplacian Ω b).graph)
    (hsmooth : ∀ k, ContDiffOn ℝ ∞ (u k) J) :
    ∃ F : ℕ → ℝ × Space d → ℝ,
      (∀ k, ContDiffOn ℝ ∞ (F k) (J ×ˢ Ω)) ∧
      (∀ k t, t ∈ J → (fun x => F k (t,x)) =ᵐ[μ Ω] u k t) ∧
      ∀ k t, t ∈ J → ∀ x ∈ Ω, negLap (fun y => F k (t,y)) x = F (k+1) (t,x) := by
  let F : ℕ → ℝ × Space d → ℝ := fun k p => representative (u k p.1) p.2
  have hs (k : ℕ) : ContDiffOn ℝ ∞ (F k) (J ×ˢ Ω) :=
    representative_shift ho u hgraph hsmooth k
  have he (k : ℕ) (t : ℝ) : (fun x => F k (t,x)) =ᵐ[μ Ω] u k t :=
    representative_ae ho (u k t)
  refine ⟨F, hs, fun k t _ => he k t, fun k t ht x hx => ?_⟩
  have hg (j : ℕ) : ContDiffOn ℝ ∞ (fun y => F j (t,y)) Ω :=
    smooth_slice (f := F j) (hs j) ht
  exact pointwise_laplacian (U := fun y => F k (t,y)) (F := fun y => F (k+1) (t,y))
    (b := b) (u := u k t) (f := u (k+1) t) ho (hgraph k t ht) (he k t) (he (k+1) t)
    (hg k) (hg (k+1)).continuousOn hx

end Kirchhoff.Weights.Domains
