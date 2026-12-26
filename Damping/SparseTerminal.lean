module

public import Damping.SparseSelection
public import Damping.TerminalPrepared

@[expose] public section

/-!
# Preparation of finite damped prefixes

The exponential estimate is required only eventually at each fixed
label. No single stage has to contain the whole infinite family. The
envelope of the approximation is changed only as a bound, keeping both
paths, all packets and all times unchanged.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.PassiveRoute
open Kirchhoff.Weights.Coupled Damping.Waits Damping.Terminal Set Filter

variable {γ φ : ℝ → ℝ} {β E R a A μ C : ℝ} {k : ℕ}

/-- The estimate is on genuine finite prefix solutions at time zero.
Generation zero and the first F label are exempt from decay. -/
def StageBound (P : Approximation β E γ) (e : Label ↪ ℕ) (μ C : ℝ) (H : ℕ → ℝ) : Prop :=
  (∀ n ∉ Set.range e, ∀ᶠ M in atTop, P.X M 0 n = 0 ∧ P.V M 0 n = 0) ∧
  ∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) → ∀ᶠ M in atTop,
    P.X M 0 (e i) ^ 2 + P.V M 0 (e i) ^ 2 ≤ (C * Real.exp (-μ * H (i.1-1))) ^ 2

theorem sparseBound_of_fill (P : Approximation β E γ) (e : Label ↪ ℕ) (u : Label → ℝ)
    (hR : 1 ≤ R) (ha : 1 < a) (hA : 1 ≤ A) (hμ : 0 < μ) (hC : 0 ≤ C)
    (hk : 1 ≤ k) (hshift : A ≤ a ^ (k-1))
    (hcap : ∀ i, Kirchhoff.freq (e i) ≤ A * freq R a i.1)
    (hfill : P.B = Frequencies.fill e u)
    (hcoeff : ∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) → u i ^ 2 ≤
      (C * Real.exp (-μ * long γ φ (tail γ φ) R a A k (i.1-1)))^2) :
    P.SparseBound φ := by
  refine ⟨R,a,A,μ,C,k,hR,ha,hA,hμ,hC,hk,hshift,Letter,.F,e,hcap,?_,?_⟩
  · intro n hn
    rw [hfill, Frequencies.fill_off e _ hn]
  intro i hi hne
  rw [hfill,Frequencies.fill_apply]
  exact hcoeff i hi hne

/-- The old bound is retained on the exceptional labels only. -/
theorem envelope_of_stages (P : Approximation β E γ) (e : Label ↪ ℕ)
    (hR : 1 ≤ R) (ha : 1 < a) (hA : 1 ≤ A) (hμ : 0 < μ) (hC : 0 ≤ C)
    (hk : 1 ≤ k) (hshift : A ≤ a ^ (k-1))
    (hcap : ∀ i, Kirchhoff.freq (e i) ≤ A * freq R a i.1)
    (h : StageBound P e μ C (long γ φ (tail γ φ) R a A k)) :
    ∃ Q : Approximation β E γ, Q.X = P.X ∧ Q.V = P.V ∧ Q.d = P.d ∧
      Q.packet = P.packet ∧ Q.SparseBound φ := by
  classical
  let u (i : Label) := if 1 ≤ i.1 ∧ i ≠ (1,.F) then
    C * Real.exp (-μ * long γ φ (tail γ φ) R a A k (i.1-1)) else P.B (e i)
  have hb (n : ℕ) : ∀ᶠ M in atTop, P.X M 0 n ^ 2 + P.V M 0 n ^ 2 ≤
      Frequencies.fill e u n ^ 2 := by
    by_cases hn : n ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hn
      rw [Frequencies.fill_apply]
      by_cases hi : 1 ≤ i.1 ∧ i ≠ (1,.F)
      · simpa only [u,ite_eq_left hi] using h.2 i hi.1 hi.2
      simpa only [u,ite_eq_right hi] using P.prepared (e i)
    filter_upwards [h.1 n hn] with M hM
    simp only [Frequencies.fill_off e u hn, hM.1, hM.2]
    norm_num
  let Q : Approximation β E γ := {P with B := Frequencies.fill e u, prepared := hb}
  refine ⟨Q,rfl,rfl,rfl,rfl,
    sparseBound_of_fill Q e u hR ha hA hμ hC hk hshift hcap rfl ?_⟩
  intro i hi hne
  simp only [u, ite_eq_left (show 1 ≤ i.1 ∧ i ≠ (1,.F) from ⟨hi,hne⟩), le_refl]

variable {p K : ℕ} [NeZero p] {f g lo hi : ℝ} {σ : Type*}
    {F : Family σ} {z : Param p}

theorem selected_terminal_data (H : Chosen F a f g lo hi K z)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∃ k : ℕ, 1 ≤ k ∧ A ≤ a ^ (k-1) ∧ Admissible γ φ a A θ k ∧
        ∀ᶠ N : ℕ in atTop, 1 ≤ (N : ℝ) ∧
          ∃ e : Label ↪ ℕ, (∀ i, e i = Frequencies.index N (Ω a f g (factors z)) i) ∧
            (∀ i, Kirchhoff.freq (e i) ≤ A * freq N a i.1) ∧
            (∀ m i, i ∈ activeAt m → Kirchhoff.freq (e i) ≤ A * freq N a (m/4)) ∧
            ∀ (β E : ℝ) (P : Approximation β E γ) (μ C : ℝ), 0 < μ → 0 ≤ C →
              StageBound P e μ C (long γ φ (tail γ φ) N a A k) →
              ∃ Q : Approximation β E γ, Q.X = P.X ∧ Q.V = P.V ∧ Q.d = P.d ∧
                Q.packet = P.packet ∧ Q.SparseBound φ := by
  obtain ⟨A,hA,θ,hθ,hθ',_,k,hk,hshift,had,hround,_⟩ :=
    schedule_for_chosen H hγ hφ hfin
  refine ⟨A,hA,θ,hθ,hθ',k,hk,hshift,had,?_⟩
  filter_upwards [hround] with N hN
  obtain ⟨hN,e,he,_,hcap,hact⟩ := hN
  exact ⟨hN,e,he,hcap,hact,fun _ _ P _ _ hμ hC =>
    envelope_of_stages P e hN H.grows hA hμ hC hk hshift hcap⟩

end Damping.Sparse
