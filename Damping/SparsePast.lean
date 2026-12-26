module

public import Damping.SparseChain
public import Damping.SparseReady

@[expose] public section

/-!
# Past bands on the glued finite chains

The coordinate is read at local time zero on each chronological arc.
No upper bound on the amplitude of the entering mode is postulated.
The initial energy and nonnegative losses give this bound on each arc.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Directions Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Passive
open Damping.Waits Filter Set Real

variable {γ φ : ℝ → ℝ} {e : Label ↪ ℕ} {b : ℕ → ℕ}
    {β E R a A B c d μ M θ : ℝ} {k K W : ℕ} {S H V : ℕ → ℝ}
    {ω δ : Label → ℝ} {i : Label} {n : ℕ}

def arcNode (C : Join.Chain β ω δ n) (i : Label) (j : ℕ) : Plane :=
  asPair.symm (C.x j i 0,C.v j i 0)

/-- The durations in the damping exponent are the actual return times
of the given chain. The introduction must precede the final node. -/
def ChainIncoming (C : Join.Chain β ω δ n) (i : Label) (g a R A B c d μ : ℝ)
    (S H : ℕ → ℝ) (W : ℕ) : Prop :=
  ∃ (p : ℕ → ℕ) (T : ℕ → Op) (G : ℕ → ℝ) (v : Plane) (s t : ℕ),
    t < n ∧ s ≤ t ∧ ‖v‖ = 1 ∧ Allowed S H W p ∧
    PastData T C.D G v s t A B c d μ (μ/4) (H (i.1-1)) ∧
    exp (2*μ*H (i.1-1)) ≤ divisor G 0 (t-s) ∧
    arcNode C i t ∈ line (travel T s t) v ∧
    ∀ j < t, arcNode C i (j+1) =
      physical T (exponent a R β g S H p C.D) j (arcNode C i j)

theorem ChainIncoming.bound {C : Join.Chain β ω δ n} {g : ℝ}
    (hin : ChainIncoming C i g a R A B c d μ S H W)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E = β + 1/2)
    (hδ : ∀ i ∈ C.I, 0 ≤ δ i) (hi : i ∈ C.I) (h0 : C.level 0 0 = E)
    (hclock : ∀ p, Allowed S H W p → LabelClock a R (μ/4) β g V S H p K W i.1 d)
    (hscale : Scale A B c 0 (freq R a i.1)) (hμ : 0 < μ)
    (hσ : S i.1 ≤ 2*H (i.1-1)) (hconst : A*(B/c) ≤ exp (μ/2*S 0)) :
    C.x 0 i 0 ^ 2 + C.v 0 i 0 ^ 2 ≤ (2 * exp (-μ * H (i.1-1))) ^ 2 := by
  obtain ⟨p,T,G,v,s,t,ht,hst,hv,hp,hpast,hexp,hline,hz⟩ := hin
  have hloss : 0 ≤ Kirchhoff.Duration.start C.paid t :=
    Finset.sum_nonneg fun _ hm => C.paid_nn hδ ((Finset.mem_range.mp hm).trans ht)
  have hlevel : C.level t 0 ≤ E :=
    (le_add_of_nonneg_right hloss).trans_eq ((C.account ht).trans h0)
  have hy : ‖(C.x t i 0,C.v t i 0)‖ ≤ 1 := by
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    exact chain_energy_controls C hβ (hlevel.trans_eq hE) hi
  have h := initial_of_past hpast (hclock p hp) hscale hv hμ rfl hσ hconst hexp hst hy
    rfl hline hz
  simpa only [arcNode,asPair_square] using pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The assertion needed by Join.of_chains, with C₀ = 2. An absent
label imposes no condition. Its introduction and all node estimates
may depend on the stage. -/
theorem eventual_chain_bound (hγ : RegularDamping γ)
    (ha : 1 < a) (h₂ : a ≤ 2) (hθ : θ < 1) (had : Admissible γ φ a M θ k)
    (hA : 1 ≤ A) (hB : 0 < B) (hc : 0 < c) (hd : 0 ≤ d) (hμ : 0 < μ)
    (K W : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ (e : Label ↪ ℕ),
      (∀ i, Kirchhoff.freq (e i) ≤ M * freq R a i.1) →
      ∀ (β E : ℝ) (b : ℕ → ℕ) (C : Join.Family e β γ b),
        β ∈ Ioc 0 (1/2) → E = β + 1/2 →
        (∀ N, 0 < N → (C N).level 0 0 = E) →
        (∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) → ∀ᶠ N in atTop, i ∈ (C N).I →
          ChainIncoming (C N) i (γ (Kirchhoff.freq (e i))) a R A B c d μ
            (short γ R a M) (long γ φ (tail γ φ) R a M k) W) →
        ∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) → ∀ᶠ N in atTop, i ∈ (C N).I →
          (C N).x 0 i 0 ^ 2 + (C N).v 0 i 0 ^ 2 ≤
            (2 * exp (-μ * long γ φ (tail γ φ) R a M k (i.1-1))) ^ 2 := by
  filter_upwards [eventual_incoming_controls hγ ha h₂ hθ had hA hB hc hd hμ K W] with R hR
  intro e hcap β E b C hβ hE h0 hin i hi hne
  obtain ⟨hclock,hscale,hσ,hconst⟩ := hR e hcap β (hβ.2.trans (by norm_num))
  filter_upwards [hin i hi hne,eventually_gt_atTop 0] with N hN hpos
  intro hmem
  exact (hN hmem).bound hβ hE (fun j _ => mul_nonneg (Real.sqrt_nonneg _)
    (hγ.2.1 _ (by unfold Kirchhoff.freq; positivity))) hmem (h0 N hpos)
    (hclock i) (hscale i.1) hμ (hσ i.1 hi) hconst

end Damping.Sparse
