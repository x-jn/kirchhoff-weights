module

public import Unified.ForecastBase

@[expose] public section

/-!
# The trial depends only on the completed part of the history

Values of old coordinates at the terminal node matter. The outgoing
cost from that node does not. This asymmetric cutoff permits a change
of the future waits in a previously solved shot.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade (Label)
open Cascade.Directions (Pair)
open Stage
open Damping.Extension (update)

variable {σ : Type} {p M K : ℕ} [NeZero p] {s : ℕ}
    {a R α μ A J E : ℝ} {V loss loss' : ℕ → ℝ}
    {X X' : Label → ℕ → Pair}

theorem model_congr (hl : ∀ u < s, loss u = loss' u) (f : ℕ → ℝ) :
    model loss f s = model loss' f s := by
  funext u
  by_cases hu : u < s
  · rw [model,model,ite_eq_left hu,ite_eq_left hu,hl u hu]
  · rw [model,model,ite_eq_right hu,ite_eq_right hu]

namespace Start

variable (c : Restore.Clock σ p (M+1)) (g : Start)
    (φ : ∀ e : Fin (M+1), ℤ → Parameter → c.Axis e → Pair)

theorem samples_congr (hx : ∀ i u, u ≤ c.center M → X i u = X' i u)
    (hl : ∀ u < c.center M, loss u = loss' u) (E : ℝ) :
    g.samples c X E loss = g.samples c X' E loss' := by
  funext e i
  unfold samples
  split
  · rename_i he
    have hs := before c he i
    have hz : (fun l => X l (c.stamp e i)) = fun l => X' l (c.stamp e i) :=
      funext fun l => hx l _ hs
    have ht : update E loss (c.stamp e i) = update E loss' (c.stamp e i) := by
      rw [← model_before loss 0 hs E,model_congr hl,model_before _ _ hs]
    rw [hz,ht]
  · rfl

theorem box_congr (hx : ∀ i u, u ≤ c.center M → X i u = X' i u)
    (hl : ∀ u < c.center M, loss u = loss' u) :
    c.forecastBox g X φ a R α μ A J E V K loss =
      c.forecastBox g X' φ a R α μ A J E V K loss' := by
  have hy : g.centerY c (c.prefixValues X) φ = g.centerY c (c.prefixValues X') φ := by
    funext e i
    unfold centerY
    split
    · rename_i he
      exact funext fun j => hx _ _ (before c he i)
    · rfl
  have hz : g.centerZ c X = g.centerZ c X' := by
    funext d u
    unfold centerZ
    split
    · rename_i hu
      exact hx _ _ hu.le
    · rfl
  have ht : g.centerE c E loss = g.centerE c E loss' := by
    rw [centerE,centerE,model_congr hl]
  rw [Restore.Clock.forecastBox,Restore.Clock.forecastBox,hy,hz,ht]

end Start
end Kirchhoff.Unified.Forecast
