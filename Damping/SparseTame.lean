module

public import Damping.SparseChange

@[expose] public section

/-!
# The guide error is controlled by the physical signed table

Each time step is charged at its source and target readings. This
also includes the changes of passive sets at an interior middle.
There is no parameter beyond the last arc, where both unused values
are set to the source parameter.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap
open Damping.Transfer.Modal (Guide)
open Finset

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {a R β C J T m : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {sign U : ℕ → ℝ} {z : c.Path} {y : Run} {Y Y₀ : c.State}
    {Q : Set (ℝ × ℝ)} {X : Guide Label Q}

theorem tame_of_steps
    (h : c.Launched a R β ω (fun i => Real.sqrt β * γ (ω i)) sign z y)
    (hx : ∀ j < c.N, X.AtStep (runTrace c β ω γ y) a R C J T m U c.short c.long c.out c.N j)
    (hs : Schedule a R U c.short c.long)
    (hd : ∀ (e : Fin M) (i k : c.Time e), k.val = i.val+1 →
      X.deviation (c.stamp e i) ≤ ‖Y e i - Y₀ e i‖ ∧
      X.targetError (c.stamp e i) ≤ ‖Y e k - Y₀ e k‖)
    (ht : ∀ j, j+1 = c.N → X.arrive j = X.source j ∧ X.source (j+1) = X.source j) :
    ∑ j ∈ range c.N, X.error (radius a R U c.short c.long c.out) j ≤
      2 * tameSum (pureWeight c.m a R U c.short c.long c.out) (c.parameters β sign z) Y Y₀ := by
  let v := radius a R U c.short c.long c.out
  let q := c.parameters β sign z
  let g (x : Reading c.m) :=
    ‖Y x.1 x.2 - Y₀ x.1 x.2‖ + v (index x) + Bootstrap.change q x
  refine charge_steps c g (X.error v) ?_ ?_
  · exact fun x => add_nonneg (add_nonneg (norm_nonneg _) (hs.radius_pos _ _).le)
      (change_positive c _ _)
  intro e i k hk
  let j := c.stamp e i
  have hu := runTrace_variation h hx ht hk
  change dist (X.source j) (X.arrive j) + dist (X.arrive j) (X.source (j+1)) ≤
    Bootstrap.change q ⟨e,i⟩ + Bootstrap.change q ⟨e,k⟩ at hu
  obtain ⟨h₀,h₁⟩ := hd e i k hk
  have hv : 0 ≤ v (c.stamp e k) := (hs.radius_pos _ _).le
  change X.deviation j + v j + (dist (X.source j) (X.arrive j) +
    dist (X.arrive j) (X.source (j+1))) + X.targetError j ≤
      ‖Y e i - Y₀ e i‖ + v j + Bootstrap.change q ⟨e,i⟩ +
      (‖Y e k - Y₀ e k‖ + v (c.stamp e k) + Bootstrap.change q ⟨e,k⟩)
  change X.deviation j ≤ _ at h₀
  change X.targetError j ≤ _ at h₁
  linarith only [h₀,h₁,hu,hv]

end Damping.Sparse
