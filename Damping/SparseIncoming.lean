module

public import Damping.SparseTerminal
public import Damping.TerminalBounds
public import Unified.StageZetaPast
public import Unified.StageNorm

@[expose] public section

/-!
# From the physical past band to time-zero coefficients

The bound at introduction comes directly from the energy of a finite
prefix. The determinant-one reduced product and the actual accumulated
damping are those of the same path. The full divisor estimate is used
only for the nonexceptional labels.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Directions Kirchhoff.Cascade.Products
open Kirchhoff.Weights.Phase Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Passive
open Damping.Waits Damping.Terminal Filter Set Real

variable {γ : ℝ → ℝ} {β E R a A B c C d α μ δ : ℝ}
    {T : ℕ → Op} {D G V S H : ℕ → ℝ} {p : ℕ → ℕ}
    {s t K W l : ℕ} {v : Plane} {P : Approximation β E γ}

/-- Square norm with the physical order of the two components. -/
theorem asPair_square (x y : ℝ) : ‖asPair.symm (x,y)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ 2 = _
  rw [Real.sq_sqrt (by positivity),Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

theorem initial_of_past
    (ht : PastData T D G v s t A B c d μ α (H (l-1)))
    (r : LabelClock a R α β δ V S H p K W l d)
    (u : Scale A B c C (freq R a l)) (hv : ‖v‖ = 1)
    (hμ : 0 < μ) (hα : α = μ/4) (hσ : S l ≤ 2*H (l-1))
    (hconst : A*(B/c) ≤ exp (μ/2*S 0))
    (hexp : exp (2*μ*H (l-1)) ≤ divisor G 0 (t-s)) (hst : s ≤ t)
    {Z : ℕ → Plane} {y : Pair} (hy : ‖y‖ ≤ 1) (hend : Z t = asPair.symm y)
    (hline : Z t ∈ line (travel T s t) v)
    (hz : ∀ j < t, Z (j+1) = physical T (exponent a R β δ S H p D) j (Z j)) :
    ‖Z 0‖ ≤ 2 * exp (-μ * H (l-1)) := by
  rw [hend] at hline
  have he : (travel T s t).det = 1 := segment_det_one ht.det s (t-s)
  have ho : Z 0 = update T (exponent a R β δ S H p D) t (travel T s t) v y 0 :=
    recover ht.det he hv hline hend (fun i _ hi => hz i (by simpa using hi))
  rw [ho]
  simpa only [mul_one] using update_norm_le hv hy
    (ht.initial r u hμ hα hσ hconst hexp hst (Nat.zero_le _))

def nodePair (P : Approximation β E γ) (M n : ℕ) (τ : ℕ → ℝ) (j : ℕ) : Plane :=
  asPair.symm (P.X M (τ j) n,P.V M (τ j) n)

/-- Matching to the physical damped transfers at a list of node times.
The times and the reduced path may depend on the finite prefix. -/
def Incoming (P : Approximation β E γ) (M n l : ℕ)
    (a R A B c d α μ : ℝ) (S H : ℕ → ℝ) (W : ℕ) : Prop :=
  ∃ (p : ℕ → ℕ) (τ : ℕ → ℝ) (T : ℕ → Op) (D G : ℕ → ℝ) (v : Plane) (s t : ℕ),
    τ 0 = 0 ∧ τ t ∈ Icc 0 (P.finish M) ∧ s ≤ t ∧ ‖v‖ = 1 ∧
    PastData T D G v s t A B c d μ α (H (l-1)) ∧
    Allowed S H W p ∧
    exp (2*μ*H (l-1)) ≤ divisor G 0 (t-s) ∧
    nodePair P M n τ t ∈ line (travel T s t) v ∧
    ∀ j < t, nodePair P M n τ (j+1) =
      physical T (exponent a R β (γ (Kirchhoff.freq n)) S H p D) j (nodePair P M n τ j)

theorem Incoming.bound {M n : ℕ} (hin : Incoming P M n l a R A B c d α μ S H W)
    (hclock : ∀ p, Allowed S H W p → LabelClock a R α β (γ (Kirchhoff.freq n)) V S H p K W l d)
    (u : Scale A B c C (freq R a l))
    (hμ : 0 < μ) (hα : α = μ/4) (hσ : S l ≤ 2*H (l-1))
    (hconst : A*(B/c) ≤ exp (μ/2*S 0)) :
    P.X M 0 n ^ 2 + P.V M 0 n ^ 2 ≤ (2 * exp (-μ * H (l-1))) ^ 2 := by
  obtain ⟨p,τ,T,D,G,v,s,t,hτ,hend,hst,hv,ht,hp,hexp,hline,hz⟩ := hin
  have hy : ‖(P.X M (τ t) n,P.V M (τ t) n)‖ ≤ 1 := by
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    exact P.component_bounds M hend n
  have h := initial_of_past ht (hclock p hp) u hv hμ hα hσ hconst hexp hst hy rfl hline hz
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h 2
  simpa only [nodePair,hτ,asPair_square] using h₂

theorem stageBound_of_incoming {e : Label ↪ ℕ}
    (hclock : ∀ i p, Allowed S H W p →
      LabelClock a R α β (γ (Kirchhoff.freq (e i))) V S H p K W i.1 d)
    (hscale : ∀ l, Scale A B c C (freq R a l))
    (hμ : 0 < μ) (hα : α = μ/4) (hσ : ∀ l ≥ 1, S l ≤ 2*H (l-1))
    (hconst : A*(B/c) ≤ exp (μ/2*S 0))
    (hoff : ∀ n ∉ Set.range e, ∀ᶠ M in atTop, P.X M 0 n = 0 ∧ P.V M 0 n = 0)
    (hin : ∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) → ∀ᶠ M in atTop,
      Incoming P M (e i) i.1 a R A B c d α μ S H W) :
    StageBound P e μ 2 H :=
  ⟨hoff,fun i hi hne => (hin i hi hne).mono fun _ h =>
    h.bound (hclock i) (hscale i.1) hμ hα (hσ i.1 hi) hconst⟩

end Damping.Sparse
