module

public import Weights.OldCutPeriod
public import Weights.OldCutCompact
public import Weights.OldPath

@[expose] public section

/-!
# Exponential approach of the normalized physical periods

The visit x(-n) is n returns away from the flight. The first return
after it is x(1), with exponent zero. In both estimates the parameter
is that of the actual current node.
-/

noncomputable section
namespace Kirchhoff.Weights.Old

open Cascade Modal Modal.Mark Filter Set Metric BoundedContinuousFunction Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
variable {S : Set (Cut.Base ι)} {x : Cut.Base ι → ℤ →ᵇ Coords r} {b : Cut r k}
    {l u : Cut.Base ι → Coords r} {μ A B K : ℝ}

theorem visits_mark {j : Fin 3}
    (hS : IsCompact S) (hx : ∀ p ∈ S, ContinuousAt x p)
    (hl : ContinuousOn l S) (hf : ∀ p ∈ S, b.Fixed j p (l p))
    (hin : ∀ p ∈ S, ∀ j, Cut.visits p (x p) j ⊆ b.source j) :
    ∀ᶠ C : ℝ in atTop, ∀ p ∈ S, ∀ n, Cut.tag n = j →
      Period.Close (cutPeriod b j (p,x p n)) (cutPeriod b j (p,l p))
        (C * ‖x p n - l p‖) := by
  let T := visitsOn S x j ∪ (fun p => (p,l p)) '' S
  have ht : IsCompact T := (compact_on hS (fun p hp => (hx p hp).continuousWithinAt) j).union
    (hS.image_of_continuousOn (continuousOn_id.prodMk hl))
  have hs : T ⊆ b.source j := by
    rintro z (hz|⟨p,hp,rfl⟩)
    · exact inside_on hS hx hin j hz
    · exact (hf p hp).mem
  filter_upwards [compact_cut ht hs] with C hC p hp n hn
  have h := hC _ (.inl (visit_mem hp hn)) _ (.inr ⟨p,hp,rfl⟩)
  rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at h

structure Approaches (b : Cut r k) (p : Cut.Base ι) (x : ℤ →ᵇ Coords r)
    (l u : Coords r) (C d : ℝ) : Prop where
  left : ∀ n : ℕ, 0 < n →
    Period.Close (cutPeriod b 0 (p,x (-(n:ℤ)))) (cutPeriod b 0 (p,l)) (C * d^n)
  right : ∀ n : ℕ,
    Period.Close (cutPeriod b 2 (p,x ((n:ℤ)+1))) (cutPeriod b 2 (p,u)) (C * d^n)

theorem geometric_power {C μ δ D : ℝ} {n : ℕ} (hC : 0 ≤ C) (hμ : δ ≤ μ)
    (hD : C ≤ D) : C * Real.exp (-μ * n) ≤ D * Real.exp (-δ)^n := by
  rw [← Real.exp_natCast_mul,mul_comm (n:ℝ)]
  exact mul_le_mul hD (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hμ) (by positivity)))
    (Real.exp_pos _).le (hC.trans hD)

theorem uniform_approach (hS : IsCompact S) (hx : ∀ p ∈ S, ContinuousAt x p)
    (hl : ContinuousOn l S) (hu : ContinuousOn u S) (hA : 0 ≤ A)
    (hc : ∀ p ∈ S, b.Continued μ A K p (x p) (l p) (u p)) :
    ∀ᶠ C : ℝ in atTop, ∀ p ∈ S, ∀ δ ≤ μ,
      Approaches b p (x p) (l p) (u p) C (Real.exp (-δ)) := by
  have hin : ∀ p ∈ S, ∀ j, Cut.visits p (x p) j ⊆ b.source j := fun p hp => (hc p hp).inside
  have h₁ := visits_mark hS hx hl (fun p hp => (hc p hp).first) hin
  have h₂ := visits_mark hS hx hu (fun p hp => (hc p hp).last) hin
  obtain ⟨L,hL,h₁',h₂'⟩ := ((eventually_ge_atTop (0:ℝ)).and (h₁.and h₂)).exists
  filter_upwards [eventually_ge_atTop (L*A)] with C hC p hp δ hδ
  have he {n : ℕ} {d : ℝ} (hd : d ≤ A * Real.exp (-μ*n)) :
      L*d ≤ C * Real.exp (-δ)^n := by
    refine (mul_le_mul_of_nonneg_left hd hL).trans ?_
    rw [← mul_assoc]
    exact geometric_power (mul_nonneg hL hA) hδ hC
  constructor
  · intro n hn
    exact (h₁' p hp _ (Cut.tag_left (by omega))).mono (he ((hc p hp).geometric.past n))
  · intro n
    exact (h₂' p hp _ (Cut.tag_right (by omega))).mono (he ((hc p hp).geometric.future n))

end Kirchhoff.Weights.Old
