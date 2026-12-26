module

public import Damping.SparseSine
public import Damping.SparsePackets
public import Weights.FactorsRound

@[expose] public section

/-!
# One cap and one offset from the chosen finite chain

Only the uniform geometric frequency bounds enter the selection of the
waiting times. The same parameters work on the rounded string and on
all bounded perturbations with whole packets of radius at most one.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.PassiveRoute
open Kirchhoff.Weights.Coupled Filter Set MeasureTheory
open Damping.Waits
open scoped ENNReal

variable {γ φ : ℝ → ℝ} {R a A μ C β : ℝ} {k : ℕ}

/-- Extension to the positive sine modes discharges the support condition
on the complement exactly, before any exponential weight is chosen. -/
theorem allWeights_of_fill (e : Label ↪ ℕ) (x v : ℝ → Label → ℝ)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ)
    (hR : 1 ≤ R) (ha : 1 < a) (hA : 1 ≤ A) (hμ : 0 < μ) (hC : 0 ≤ C) (hβ : 0 < β)
    (hk : 1 ≤ k) (hshift : A ≤ a ^ (k-1))
    (hcap : ∀ i, Kirchhoff.freq (e i) ≤ A * freq R a i.1)
    (hcoeff : ∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) →
      x 0 i ^ 2 + v 0 i ^ 2 ≤
        (C * Real.exp (-μ * long γ φ (tail γ φ) R a A k (i.1-1)))^2) :
    String.AllWeights φ
      (String.unweight (Kirchhoff.Rescale.X β (fun t => Frequencies.fill e (x t))) 0)
      (String.slots (Kirchhoff.Rescale.V β (fun t => Frequencies.fill e (v t))) 0) := by
  refine allWeights_of_rescaled .F hγ hφ hfin hR ha hA hμ hC hβ hk hshift hcap ?_ ?_
  · exact fun _ hn => ⟨Frequencies.fill_off e _ hn,Frequencies.fill_off e _ hn⟩
  intro i hi hne
  simpa only [Frequencies.fill_apply] using hcoeff i hi hne

variable {p K : ℕ} [NeZero p] {f g lo hi : ℝ} {σ : Type*}
    {F : Family σ} {z : Param p}

/-- A single scale-independent choice for the actual chain. The two
bounds in the first conclusion cover every label and every active edge.
The last conclusion includes every frequency in a perturbed cluster. -/
theorem schedule_for_chosen (H : Chosen F a f g lo hi K z)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ) :
    let Ω₀ := Ω a f g (factors z)
    ∃ A : ℝ, 1 ≤ A ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1) ∧
      ∃ k : ℕ, 1 ≤ k ∧ A ≤ a ^ (k-1) ∧ Admissible γ φ a A θ k ∧
        (∀ᶠ N : ℕ in atTop, 1 ≤ (N : ℝ) ∧
          ∃ e : Label ↪ ℕ, (∀ i, e i = Frequencies.index N Ω₀ i) ∧
            (∀ i, Kirchhoff.freq (e i) = (Frequencies.ω N Ω₀ i : ℝ)) ∧
            (∀ i, Kirchhoff.freq (e i) ≤ A * freq N a i.1) ∧
            (∀ m i, i ∈ activeAt m → Kirchhoff.freq (e i) ≤ A * freq N a (m/4))) ∧
        ∀ C₀ : ℝ, ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ ∀ w : Label → ℝ,
          (∀ i, |w i - R * Ω₀ i| ≤ C₀) → ∀ (i : Label) (y : ℝ), |y - w i| ≤ 1 →
            1 ≤ y ∧ y ≤ A * freq R a i.1 ∧
            ∀ m, i ∈ activeAt m → y ≤ A * freq R a (m/4) := by
  intro Ω₀
  have hlow := mul_pos H.lower H.low
  have hhigh := mul_pos (H.lower.trans H.ordered) (H.low.trans (H.ratio.1.trans H.ratio.2))
  obtain ⟨A,hA,θ,hθ,hθ',hreg,k,hk,hshift,had,hcap⟩ :=
    common_schedule hγ hφ hfin H.grows hlow hhigh.le
  have hΩ (i : Label) : f * lo ≤ Ω₀ i :=
    (le_mul_of_one_le_right hlow.le (one_le_pow₀ H.grows.le)).trans (H.bounds i).1
  have hu (i : Label) : Ω₀ i ≤ a ^ i.1 * (g * hi) :=
    (H.bounds i).2.trans_eq (mul_comm _ _)
  have hact {m : ℕ} {i : Label} (h : i ∈ activeAt m) : i.1 ≤ m/4 + 1 := by
    rcases mem_active_generation h with h'|h' <;> omega
  refine ⟨A,hA,θ,hθ,hθ',hreg,k,hk,hshift,had,?_,?_⟩
  · have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [H.admissible,ht.eventually (hcap (1/2))] with N hN h
    have hbound (j : ℕ) (i : Label) (hij : i.1 ≤ j+1) :
        Kirchhoff.freq (hN.embedding i) ≤ A * freq N a j := by
      rw [hN.freq_embedding]
      exact (h.2 j i.1 hij _ _ _ (hΩ i) (hu i) (hN.rounding i)
        (by rw [sub_self, abs_zero]; norm_num)).2
    exact ⟨h.1,hN.embedding,fun _ => rfl,hN.freq_embedding,
      fun i => hbound _ i (Nat.le_succ _), fun m i hi' => hbound _ i (hact hi')⟩
  · intro C₀
    filter_upwards [hcap C₀] with R h
    refine ⟨h.1,?_⟩
    intro w hw i y hy
    have hf := h.2 i.1 i.1 (Nat.le_succ _) _ _ y (hΩ i) (hu i) (hw i) hy
    exact ⟨hf.1,hf.2,fun m hi' => (h.2 (m/4) i.1 (hact hi') _ _ y
      (hΩ i) (hu i) (hw i) hy).2⟩

end Damping.Sparse
