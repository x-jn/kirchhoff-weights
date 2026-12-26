module

public import Unified.SelectBudget
public import Unified.SelectRegular
public import Weights.PhaseDrift

@[expose] public section

/-!
# Choosing the count and closing the prediction estimates

The old sample is used with its accumulated tolerance. The two new
samples fit into half of the fixed tolerance. This leaves the full
current correction charge free for the nonlinear extension.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.Factors Weights.Phase
open Forecast (Parameter Window)

variable {r : HalfStay.Route} {K M p : ℕ} [NeZero p] {F G : Models} {q₀ : Parameter}
    {a f g θ μ δ ν α D Z R : ℝ} {z : Values p} {b : Levels} {V S H : ℕ → ℝ}
    {w : Label → ℝ} {e : ℕ → ℕ} {U : Label → ℕ → Op}

theorem AtScale.choose
    (h : AtScale r K F G q₀ a f g z b θ μ δ ν α D Z R V S H)
    (hw : ∀ i, |w i - R * Ω a f g z i| ≤ D)
    (he : ∀ j, e j ≤ width K)
    (hp : RoutePass r S H e U K M (reserve b.η (b.charges a R α V S H K Z) M))
    (hu : RegularPath r S H e K M U b.C b.q (allowance δ (b.charges a R α V S H K Z) M))
    {u : ℕ → Parameter} {v : ℕ → ℕ → Parameter} {g₀ V₀ ε : ℝ}
    (hwin : Window (minimum S H M) (width K) (minimum S H (M+1)) q₀ g₀ V₀ ε u v)
    (hε : ε ≤ ν) (hv : V₀ ≤ ν) (post : ℕ → Label → ℕ → Op)
    (hd : ∀ n i t, (path (middle S H e M) U (physical F a f g z w R M) v post n i t).det = 1)
    (ht : ∀ n i j, post n i (middle S H e M+n+1+j) =
        (physical G a f g z w R M i).arc j (v n (n+1+j))) :
    let T := path (middle S H e M) U (physical F a f g z w R M) v post
    ∃ n : ℕ, Selected r S H e K M U T b.η (reserve b.η (b.charges a R α V S H K Z) M) n ∧
      RegularPath r S H (schedule S H e M n) K (M+1) (T n) b.C b.q
        (allowance δ (b.charges a R α V S H K Z) M) := by
  have hlim := h.half.allowance_bounds M
  have hA := (h.ready.regular e M U (hu.mono hlim.2)).1
  have hη := h.setup.margin
  obtain ⟨n,hs⟩ := h.ready.available hw post he
    ((h.ready.loss.bounds M).2.trans (by linarith only [hη]))
    hp hA hwin (hε.trans h.accepted) (hv.trans h.accepted)
  have hf := h.setup.both.physical h.ready.clock.rpos h.ready.clock.growth.le h.displacement
    (h.large.trans h.within) hw M
  have hc := h.setup.upper.le
  have hcost := h.cost.trans hlim.1
  exact ⟨n,hs,hs.regular hu hc (hε.trans h.within) ((half_pos h.tolerance).le.trans hlim.1)
    ((mul_le_mul_of_nonneg_left (add_le_add hε h.large) hc).trans hcost)
    ((mul_le_mul_of_nonneg_left (hv.trans (le_add_of_nonneg_right h.predict.le)) hc).trans hcost)
    hf hwin (hd n) (ht n)⟩

end Kirchhoff.Unified.Select
