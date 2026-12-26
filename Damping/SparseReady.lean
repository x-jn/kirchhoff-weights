module

public import Damping.SparseIncoming
public import Damping.SparseClosure

@[expose] public section

/-!
# The coefficient estimate with the actual long waits

The frequency cap, the short-wait growth, and the constants needed by
the physical past estimate all hold at the same scale. The only input
about a particular prefix family concerns its support and incoming
band equations. The introduction bound follows from its energy.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Passive
open Damping.Waits Damping.Terminal Filter Set Real

variable {γ φ : ℝ → ℝ} {a A B c d μ M θ : ℝ} {k : ℕ}

/-- The fixed constant in the physical past estimate is absorbed
uniformly in all labels, before choosing a terminal generation. -/
theorem eventual_incoming_controls (hγ : RegularDamping γ)
    (ha : 1 < a) (h₂ : a ≤ 2) (hθ : θ < 1) (had : Admissible γ φ a M θ k)
    (hA : 1 ≤ A) (hB : 0 < B) (hc : 0 < c) (hd : 0 ≤ d) (hμ : 0 < μ)
    (K W : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ (e : Label ↪ ℕ),
      (∀ i, Kirchhoff.freq (e i) ≤ M * freq R a i.1) →
      ∀ β : ℝ, β ≤ 1 →
        let U := ups γ R a M
        let S := short γ R a M
        let H := long γ φ (tail γ φ) R a M k
        (∀ i p, Allowed S H W p →
          LabelClock a R (μ/4) β (γ (Kirchhoff.freq (e i))) U S H p K W i.1 d) ∧
        (∀ l, Scale A B c 0 (freq R a l)) ∧
        (∀ l ≥ 1, S l ≤ 2*H (l-1)) ∧ A*(B/c) ≤ exp (μ/2*S 0) := by
  have hf := Family.of_admissible ha had
  have ht := Real.tendsto_exp_atTop.comp
    (hf.lower_zero.const_mul_atTop (show 0 < μ/2 by positivity))
  have hstep : a ^ θ ≤ 2 :=
    ((Real.rpow_le_rpow_of_exponent_le ha.le hθ.le).trans_eq (Real.rpow_one a)).trans h₂
  filter_upwards [hf.damping_ready (show 0 < μ/4 by positivity) K W hd,
    scale_of_large hA hB hc (le_refl (0:ℝ)),ht.eventually (eventually_ge_atTop (A*(B/c))),
    had.1] with R hR hscale hconst hs
  intro e hcap β hβ U S H
  have hσ (l : ℕ) (hl : 1 ≤ l) : S l ≤ 2 * H (l-1) := by
    cases l with
    | zero => omega
    | succ j =>
      rw [Nat.succ_sub_one]
      exact (hs.1 j).2.2.2.2.1.trans
        (mul_le_mul hstep (hR.upper j) (zero_le_one.trans (hR.Sle j)) zero_le_two)
  have hclock (i : Label) (p : ℕ → ℕ) (hp : Allowed S H W p) :
      LabelClock a R (μ/4) β (γ (Kirchhoff.freq (e i))) (ups γ R a M) S H p K W i.1 d := by
    have hn : 0 ≤ Kirchhoff.freq (e i) := by unfold Kirchhoff.freq; positivity
    exact ⟨hR,hp,hβ,hγ.2.1 _ hn,
      (hs.1 i.1).2.2.2.2.2.2.2.1 _ hn (hcap i)⟩
  exact ⟨hclock,
    fun l => hscale _ (le_mul_of_one_le_right hR.rpos.le (one_le_pow₀ ha.le)),hσ,hconst⟩

theorem eventual_stageBound (hγ : RegularDamping γ)
    (ha : 1 < a) (h₂ : a ≤ 2) (hθ : θ < 1) (had : Admissible γ φ a M θ k)
    (hA : 1 ≤ A) (hB : 0 < B) (hc : 0 < c) (hd : 0 ≤ d) (hμ : 0 < μ)
    (K W : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ (e : Label ↪ ℕ),
      (∀ i, Kirchhoff.freq (e i) ≤ M * freq R a i.1) →
      ∀ (β E : ℝ) (P : Approximation β E γ),
        (∀ n ∉ Set.range e, ∀ᶠ m in atTop, P.X m 0 n = 0 ∧ P.V m 0 n = 0) →
        (∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) → ∀ᶠ m in atTop,
          Incoming P m (e i) i.1 a R A B c d (μ/4) μ
            (short γ R a M) (long γ φ (tail γ φ) R a M k) W) →
        StageBound P e μ 2 (long γ φ (tail γ φ) R a M k) := by
  filter_upwards [eventual_incoming_controls hγ ha h₂ hθ had hA hB hc hd hμ K W] with R hR
  intro e hcap β E P hoff hin
  obtain ⟨hclock,hscale,hσ,hconst⟩ := hR e hcap β (P.hβ.2.trans (by norm_num))
  exact stageBound_of_incoming hclock hscale hμ rfl hσ hconst hoff hin

end Damping.Sparse
