module

public import Weights.PhaseZeta
public import Weights.FactorsPreparation

@[expose] public section

/-!
# The return blocks used for exponential preparation

The trace margin is imposed only at the distinguished marks from the
finite chain. A multiplier is compared with the trace of the marked
period in the same time unit as the actual return. Negative expanding
eigenvalues are permitted.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Coupled

variable {r : HalfStay.Route} {K a b n s t : ℕ} {i : Label}
    {S H g : ℕ → ℝ} {e : ℕ → ℕ} {μ : ℝ}

/-- The first component of the preparation estimate for a chosen route. -/
def PreparationRate (r : HalfStay.Route) (μ : ℝ) : Prop :=
  ∀ i m, preparationMark i m → ∀ z : ℝ, |z - Elliptic.tr (r.U i m)| ≤ μ →
    2 < |z| ∧ ∀ b : ℝ, 1 ≤ |b| → b+b⁻¹ = z → Real.exp (4*μ) < |b|

/-- Signed divisors are the expanding eigenvalues of nearby period
matrices at the distinguished returns. Other steps have no trace
condition. -/
def Tracks (r : HalfStay.Route) (i : Label) (μ : ℝ) (S H : ℕ → ℝ)
    (e : ℕ → ℕ) (g : ℕ → ℝ) (s t : ℕ) : Prop :=
  ∀ j, s ≤ j → j < t → ∀ m, preparationMark i m → inStay S H e m j →
    |g j + (g j)⁻¹ - Elliptic.tr (r.U i m)| ≤ μ

theorem Tracks.growth (ht : Tracks r i μ S H e g s t)
    (hr : PreparationRate r μ) (hμ : 0 ≤ μ) (hg : ∀ j, 1 ≤ |g j|)
    {j m : ℕ} (hs : s ≤ j) (ht' : j < t)
    (hm : preparationMark i m) (hj : inStay S H e m j) :
    Real.exp (2*μ) ≤ |g j| :=
  (Real.exp_le_exp.mpr (show 2*μ ≤ 4*μ by linarith)).trans
    ((hr _ _ hm _ (ht _ hs ht' _ hm hj)).2 _ (hg _) rfl).le

/-- The initial F₁ exception is absent whenever the outer node is
strictly positive. -/
theorem Tracks.past (ht : Tracks r i μ S H e g (pastStart S H e K i) (pastStop S H e i))
    (hr : PreparationRate r μ) (hμ : 0 ≤ μ) (hg : ∀ j, 1 ≤ |g j|)
    (hK : 2 ≤ K) (hi : 1 ≤ i.1) (hne : i ≠ (1,Letter.F)) :
    Real.exp (2*μ*H (i.1-1)) ≤ divisor (magnitude (shift g (pastStart S H e K i)))
      0 (pastLength S H e K i) := by
  refine past_growth hμ hK hi hne (fun j => hg _) ?_
  intro j hj hs
  unfold pastLength at hj
  exact ht.growth hr hμ hg (Nat.le_add_right ..) (by omega)
    (Or.inr ⟨hi,Or.inr rfl⟩) hs

theorem Tracks.earlier (ht : Tracks r i μ S H e g (pastStart S H e K i) (pastStop S H e i))
    (hr : PreparationRate r μ) (hμ : 0 ≤ μ) (hg : ∀ j, 1 ≤ |g j|)
    (hK : 2 ≤ K) (hi : 1 ≤ i.1) (hs : 0 < pastStart S H e K i) :
    Real.exp (2*μ*H (i.1-1)) ≤ divisor (magnitude (shift g (pastStart S H e K i)))
      0 (pastLength S H e K i) := by
  apply ht.past hr hμ hg hK hi
  rintro rfl
  simp [pastStart,Nat.sub_eq_zero_of_le (show 1 ≤ K by omega)] at hs

/-- The final n returns in the chronological direction. -/
theorem last_incoming (S H : ℕ → ℝ) (e : ℕ → ℕ) (hab : a < b)
    (hn : n ≤ minimum S H b) :
    let s := middle S H e a
    let t := middle S H e b
    n ≤ t-s ∧ ∀ j, t-s-n ≤ j → j < t-s → inStay S H e b (s+j) := by
  cases b with
  | zero => omega
  | succ b =>
    have h₁ := (middle_strict S H e).monotone (Nat.le_of_lt_succ hab)
    have h₂ := middle_le_out S H e b
    have h₃ := middle_next S H e b
    have h₄ := middle_le_out S H e (b+1)
    have h₅ := inCut_next S H e b
    intro s t
    unfold s t
    refine ⟨by omega,fun j hj hk => ?_⟩
    unfold inStay
    constructor <;> omega

/-- The final n returns in the reversed direction. The flight following
the outgoing half is outside this suffix. -/
theorem last_outgoing (S H : ℕ → ℝ) (e : ℕ → ℕ) (hab : a < b)
    (hn : n ≤ outgoing S H e a) :
    let s := middle S H e a
    let t := middle S H e b
    n ≤ t-s ∧ ∀ j, t-s-n ≤ j → j < t-s → inStay S H e a (t-(j+1)) := by
  have h₁ := out_lt_next S H e a
  have h₂ := (middle_strict S H e).monotone (show a+1 ≤ b by omega)
  have h₃ := in_le_middle S H e a
  unfold outgoing at hn
  unfold outCut at h₁
  intro s t
  unfold s t
  refine ⟨by omega,fun j hj hk => ?_⟩
  unfold inStay outCut
  constructor <;> omega

theorem Tracks.incoming (ht : Tracks r i μ S H e g (middle S H e a) (middle S H e b))
    (hr : PreparationRate r μ) (hμ : 0 ≤ μ) (hg : ∀ j, 1 ≤ |g j|)
    (hm : preparationMark i b) (hab : a < b) (hn : n ≤ minimum S H b) :
    let s := middle S H e a
    let t := middle S H e b
    n ≤ t-s ∧ ∀ j, t-s-n ≤ j → j < t-s →
      Real.exp (2*μ) ≤ magnitude (shift g s) j := by
  obtain ⟨hl,hs⟩ := last_incoming S H e hab hn
  refine ⟨hl,fun j hj hk => ?_⟩
  exact ht.growth hr hμ hg (Nat.le_add_right ..) (by omega) hm (hs j hj hk)

theorem Tracks.outgoing (ht : Tracks r i μ S H e g (middle S H e a) (middle S H e b))
    (hr : PreparationRate r μ) (hμ : 0 ≤ μ) (hg : ∀ j, 1 ≤ |g j|)
    (hm : preparationMark i a) (hab : a < b) (hn : n ≤ Phase.outgoing S H e a) :
    let s := middle S H e a
    let t := middle S H e b
    n ≤ t-s ∧ ∀ j, t-s-n ≤ j → j < t-s →
      Real.exp (2*μ) ≤ magnitude (mirror g t) j := by
  obtain ⟨hl,hs⟩ := last_outgoing S H e hab hn
  refine ⟨hl,fun j hj hk => ?_⟩
  exact ht.growth hr hμ hg (by omega) (by omega) hm (hs j hj hk)

end Kirchhoff.Weights.Phase
