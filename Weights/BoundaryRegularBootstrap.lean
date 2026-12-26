module

public import Weights.BoundaryRegularSolve
public import Weights.BoundaryRegularSweep

/-!
# Smooth dependence on time and graph displacement

At each finite order the variational equation transfers regularity from
the L² values to the L² gradient. The weak parameter derivative then gives
the next order for the values. The induction runs over arbitrary smooth
graph towers, including their time derivatives.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.BoundaryJet

open Set
open scoped ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {x₀ : Space d} {b : Boundary}
  {J : Set ℝ} {Q : Set (Space d)} (C : GraphChart Ω x₀)

/-- Transfer finite or infinite order parameter control through the
translated shifted equation. -/
theorem tr_gradient_smooth (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hQ : Q ⊆ C.P) (hi : ∀ p ∈ Q, (formOp Ω b (C.Φ p) (C.Ψ p)).IsInvertible)
    {u f : ℝ → H Ω} {n : ℕ∞ω} (hn : n ≤ ∞)
    (hu : ContDiffOn ℝ n (fun z => tr C z.2 (u z.1)) (J ×ˢ Q))
    (hf : ContDiffOn ℝ n (fun z => tr C z.2 (f z.1)) (J ×ˢ Q))
    (i : Fin d) :
    ContDiffOn ℝ n
      (fun z => tr C z.2 (gradient Ω b (lift b (u z.1) (f z.1)) i)) (J ×ˢ Q) := by
  have h₂ : MapsTo Prod.snd (J ×ˢ Q) Q := fun _ hz => hz.2
  have hA := ((solver_smooth C ho hb hQ hi i).of_le hn).comp contDiffOn_snd h₂
  refine (hA.clm_apply (hf.add hu)).congr ?_
  intro z hz
  have h := solver_apply C ho hb (hQ hz.2) (hi z.2 hz.2) i (u z.1) (f z.1)
  rw [map_add] at h
  exact h.symm

theorem tr_tower_finite (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hJ : Convex ℝ J) (hJ' : UniqueDiffOn ℝ J)
    (hQ : Q ⊆ C.P) (hoQ : IsOpen Q) (hcQ : Convex ℝ Q)
    (hi : ∀ p ∈ Q, (formOp Ω b (C.Φ p) (C.Ψ p)).IsInvertible)
    (n : ℕ) (u : ℕ → ℝ → H Ω)
    (hgraph : ∀ k, ∀ t ∈ J, (u k t,u (k+1) t) ∈ (laplacian Ω b).graph)
    (hsmooth : ∀ k, ContDiffOn ℝ ∞ (u k) J) :
    ∀ k, ContDiffOn ℝ n (fun z => tr C z.2 (u k z.1)) (J ×ˢ Q) := by
  induction n generalizing u with
  | zero =>
    intro k
    rw [Nat.cast_zero, contDiffOn_zero]
    exact (tr_continuous C ho hb (hsmooth k).continuousOn).mono
      (prod_mono Subset.rfl hQ)
  | succ n ih =>
    intro k
    have hval := ih u hgraph hsmooth
    have hgrad := tr_gradient_smooth C ho hb hQ hi (by simp : (n : ℕ∞ω) ≤ ∞)
      (u := u k) (f := u (k+1)) (hval k) (hval (k+1))
    let v (l : ℕ) := derivWithin (u l) J
    have hv (l : ℕ) : ContDiffOn ℝ ∞ (v l) J := (hsmooth l).derivWithin hJ' (by simp)
    have hg (l : ℕ) (t : ℝ) (ht : t ∈ J) : (v l t,v (l+1) t) ∈ (laplacian Ω b).graph :=
      graph_deriv ho hJ' (hgraph l) (hsmooth l) (hsmooth (l+1)) ht
    let g (t : ℝ) := gradient Ω b (lift b (u k t) (u (k+1) t))
    have hw (t : ℝ) (ht : t ∈ J) : IsWeakGradient (u k t) (g t) := by
      have h := gradient_weak (lift b (u k t) (u (k+1) t))
      rw [embedding_lift ho (hgraph k t ht)] at h
      exact h
    rw [Nat.cast_succ]
    exact tr_succ C ho hb hJ hJ' hQ hoQ hcQ (hsmooth k) hw (ih v hg hv k) hgrad

end Kirchhoff.Weights.Domains.BoundaryJet
