module

public import Damping.SparseTerminal
public import Unified.JoinApprox

@[expose] public section

/-!
# Initial estimates on the actual stopped arcs

Only generation zero and the first F need the energy estimate instead
of the incoming bound. They are included in the same envelope used
in the construction of the prefix approximation.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Unified.Join Damping.Arcs
open Damping.Terminal Damping.Waits Filter Set

variable {γ φ : ℝ → ℝ} {e : Label ↪ ℕ} {b : ℕ → ℕ}
    {β E R a A μ C₀ : ℝ} {k : ℕ}

/-- This is an estimate on the actual coefficients of the finite
chain before gluing, not on an envelope supplied by compactness. -/
def ChainBound (C : Family e β γ b) (μ C₀ : ℝ) (H : ℕ → ℝ) : Prop :=
  ∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) → ∀ᶠ N in atTop, i ∈ (C N).I →
    (C N).x 0 i 0 ^ 2 + (C N).v 0 i 0 ^ 2 ≤ (C₀ * Real.exp (-μ * H (i.1-1))) ^ 2

theorem chain_energy_controls {ω δ : Label → ℝ} {n : ℕ} (C : Chain β ω δ n)
    (hβ : β ∈ Ioc 0 (1/2)) {s : ℕ} (hE : C.level s 0 ≤ β + 1/2)
    {i : Label} (hi : i ∈ C.I) :
    |C.x s i 0| ≤ 1 ∧ |C.v s i 0| ≤ 1 := by
  have hx : C.x s i 0 ^ 2 ≤ mass C.I (C.x s) 0 :=
    Finset.single_le_sum (f := fun j => C.x s j 0 ^ 2) (fun _ _ => sq_nonneg _) hi
  have hv : C.v s i 0 ^ 2 ≤ mass C.I (C.v s) 0 :=
    Finset.single_le_sum (f := fun j => C.v s j 0 ^ 2) (fun _ _ => sq_nonneg _) hi
  have hx₀ := (sq_nonneg _).trans hx
  have hv₀ := (sq_nonneg _).trans hv
  unfold Chain.level energy Damping.Arcs.potential at hE
  have h₁ : mass C.I (C.x s) 0 ≤ 1 := by
    by_contra! hh
    nlinarith only [hE,hv₀,hh,mul_nonneg hβ.1.le (sub_nonneg.mpr hh.le),
      sq_nonneg (mass C.I (C.x s) 0 - 1)]
  have h₂ : mass C.I (C.v s) 0 ≤ 1 := by
    linarith only [hE,hβ.2,mul_nonneg hβ.1.le hx₀,sq_nonneg (mass C.I (C.x s) 0)]
  constructor
  · exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa only [sq_abs, one_pow] using hx.trans h₁)
  · exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa only [sq_abs, one_pow] using hv.trans h₂)

theorem ChainBound.envelope {H : ℕ → ℝ} {C : Family e β γ b}
    (h : ChainBound C μ C₀ H) (hβ : β ∈ Ioc 0 (1/2)) (hE : E = β + 1/2)
    (hi : ∀ N, 0 < N → (C N).level 0 0 = E) :
    ∃ B : Label → ℝ,
      (∀ i, ∀ᶠ N in atTop, i ∈ (C N).I →
        (C N).x 0 i 0 ^ 2 + (C N).v 0 i 0 ^ 2 ≤ B i ^ 2) ∧
      ∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) →
        B i ^ 2 ≤ (C₀ * Real.exp (-μ * H (i.1-1))) ^ 2 := by
  classical
  let B (i : Label) := if 1 ≤ i.1 ∧ i ≠ (1,.F) then C₀ * Real.exp (-μ * H (i.1-1)) else 2
  refine ⟨B,?_,?_⟩
  · intro i
    by_cases hgood : 1 ≤ i.1 ∧ i ≠ (1,.F)
    · simpa only [B,ite_eq_left hgood] using h i hgood.1 hgood.2
    filter_upwards [eventually_gt_atTop 0] with N hN
    intro hmem
    obtain ⟨hx,hv⟩ := chain_energy_controls (C N) hβ ((hi N hN).trans hE).le hmem
    simp only [B,ite_eq_right hgood]
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [sq_abs] at h₁ h₂
    linarith only [h₁,h₂]
  intro i hi hne
  simp only [B,ite_eq_left (show 1 ≤ i.1 ∧ i ≠ (1,.F) from ⟨hi,hne⟩),le_refl]

/-- Insert the common envelope in the actual compactness construction.
All other inputs are precisely the finite-arc moment, duration, and
energy estimates used in Join.of_chains. -/
theorem sparseBound_of_chains (C : Family e β γ b)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E = β + 1/2)
    (hg : ∀ i, 0 ≤ γ (Kirchhoff.freq (e i)))
    (hb : StrictMono b) (h0 : b 0 = 0)
    {l u : ℕ → ℝ} (hl : ∀ j, 0 < l j) (hu : Summable u)
    (hd : ∀ N j, j < N → spans b (C N).step N j ∈ Icc (l j) (u j))
    (hi : ∀ N, 0 < N → (C N).level 0 0 = E)
    (hc : ∀ N, 0 < N → Kirchhoff.Duration.start (C N).paid (b N) ≤ E/4)
    {P : ℕ → Finset Label} {L : Label → ℝ}
    (high : ∀ r : ℝ, ∀ᶠ j in atTop, ∀ i ∈ P j, r ≤ Kirchhoff.freq (e i))
    (ha : ∀ i, 0 ≤ L i) (hr : ∀ q : ℕ, Summable (fun i => Kirchhoff.freq (e i)^q * L i))
    (hs : 2 * (∑' i, L i ^ 2) ≤ E/4)
    (hp : ∀ N j, j < N → ∀ s ∈ Finset.Ico (b j) (b (j+1)),
      ∀ i ∈ (C N).I, i ∉ P j → ∀ t ∈ Icc 0 ((C N).D s),
        |(C N).x s i t| ≤ L i ∧ |(C N).v s i t| ≤ L i)
    (hR : 1 ≤ R) (hgrows : 1 < a) (hA : 1 ≤ A) (hμ : 0 < μ) (hC : 0 ≤ C₀)
    (hk : 1 ≤ k) (hshift : A ≤ a ^ (k-1))
    (hcap : ∀ i, Kirchhoff.freq (e i) ≤ A * freq R a i.1)
    (hcoeff : ChainBound C μ C₀ (long γ φ (tail γ φ) R a A k)) :
    ∃ Q : Approximation β E γ, Q.SparseBound φ ∧
      Q.packet = (fun j => (P j).map e) ∧ Q.A = Frequencies.fill e L ∧
      Q.d = (fun N => spans b (C N).step N) ∧
      Q.X = (fun N => modes e (C N).I (C N).motion.X) ∧
      Q.V = (fun N => modes e (C N).I (C N).motion.V) := by
  obtain ⟨B,hB,hdecay⟩ := hcoeff.envelope hβ hE hi
  obtain ⟨Q,hfill,hQ⟩ := of_chains e C hβ hE hg hb h0 hl hu hd hi hc high ha hr hs hp hB
  exact ⟨Q,sparseBound_of_fill Q e B hR hgrows hA hμ hC hk hshift hcap hfill hdecay,hQ⟩

end Damping.Sparse
