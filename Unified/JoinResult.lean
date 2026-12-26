module

public import Unified.JoinPrefix
public import Damping.SparseTerminal
public import Damping.TerminalStrong

@[expose] public section

/-! # Thresholds and compactness for finite shooting data

Fix the entire waiting family before choosing the lower bound on R.
The boundary times and both paths below come from the same returns.
-/

noncomputable section
namespace Kirchhoff.Unified.Join
open Cascade Filter Set Damping Damping.Arcs
open Damping.Waits (ups short long tail)
open scoped Topology

variable {a R c T K β E L α μ B θ : ℝ} {γ φ : ℝ → ℝ}
    {U S : ℕ → ℝ} {p : ℕ → ℕ} {W k : ℕ} {e : Label ↪ ℕ}

/-- A uniform estimate for all prefix lengths and all delay choices.
The convergence rate may depend on the fixed family of waits. -/
theorem small_after_fixing {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}
    (h : Stage.Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hE : 0 < E) (K T : ℝ) (W : ℕ) :
    ∀ᶠ R : ℝ in atTop, Stage.Schedule a R (𝒰 R) (𝒮 R) (ℋ R) ∧
      4 * ceiling K * T * (Stage.count W * Stage.total a R (𝒰 R) (ℋ R)) ≤ E/4 ∧
      2 * (∑' i : Label, envelope (factor (ceiling K) T) α (𝒮 R) i ^ 2) ≤ E/4 := by
  have ht := (h.total_tendsto.const_mul (Stage.count W)).const_mul (4 * ceiling K * T)
  rw [mul_zero,mul_zero] at ht
  exact h.schedules.and ((ht.eventually_le_const (by positivity : 0 < E/4)).and
    (envelope_small h hα _ hE))

theorem FiniteEstimates.sparse
    {C : Family e β γ (boundary S (long γ φ (tail γ φ) R a L k) p)}
    (g : FiniteEstimates a R c T K α E μ B U S (long γ φ (tail γ φ) R a L k) p C)
    (h : Stage.Schedule a R U S (long γ φ (tail γ φ) R a L k))
    (hp : Stage.Allowed S (long γ φ (tail γ φ) R a L k) W p)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E = β+1/2) (hγ : RegularDamping γ)
    (hc : 0 < c) (hT : 0 < T) (hK : 0 ≤ K) (hα : 0 < α)
    (hL : 1 ≤ L) (hμ : 0 < μ) (hB : 0 ≤ B) (hk : 1 ≤ k) (hshift : L ≤ a ^ (k-1))
    (hcap : ∀ i, freq (e i) ≤ L * Damping.Waits.freq R a i.1)
    (hpaid : 4 * ceiling K * T *
      (Stage.count W * Stage.total a R U (long γ φ (tail γ φ) R a L k)) ≤ E/4)
    (hsmall : 2 * (∑' i, envelope (factor (ceiling K) T) α S i ^ 2) ≤ E/4) :
    ∃ Q : Damping.Terminal.Approximation β E γ, Q.SparseBound φ ∧
      Q.d = (fun N => spans (boundary S (long γ φ (tail γ φ) R a L k) p) (C N).step N) ∧
      Q.X = (fun N => modes e (C N).I (C N).motion.X) ∧
      Q.V = (fun N => modes e (C N).I (C N).motion.V) := by
  have hg (i) : 0 ≤ γ (freq (e i)) := hγ.2.1 _ (by unfold freq; positivity)
  obtain ⟨Q,hfill,hQ⟩ := g.approximation h hp hβ hE hg hc hT hK hα hcap hpaid hsmall
  refine ⟨Q,Damping.Sparse.sparseBound_of_fill Q e _ h.scale h.growth hL hμ hB hk hshift
    hcap hfill ?_,hQ⟩
  intro i hi hne
  simp only [dataBound,ite_eq_left (show 1 ≤ i.1 ∧ i ≠ (1,.F) from ⟨hi,hne⟩),le_refl]

end Kirchhoff.Unified.Join
