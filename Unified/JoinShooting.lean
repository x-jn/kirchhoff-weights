module

public import Unified.JoinResult
public import Unified.Criterion

@[expose] public section

/-! # Passing from a finite shooting theorem to one real trajectory -/

noncomputable section
namespace Kirchhoff.Unified.Join
open Cascade Filter Set Damping
open Cascade.Factors Cascade.PassiveRoute Weights.Coupled
open Damping.Waits (ups short long tail Admissible)
open scoped Topology

variable {a f g lo hi c T K β E L α μ B θ : ℝ} {γ φ : ℝ → ℝ}
    {W k period band : ℕ} [NeZero period] {σ : Type*}
    {F : Cascade.PassiveRoute.Family σ} {z : Param period}

/-- This is a condition solely on restart times, profiles, and central
pairs of exact finite arcs. Every constant in the condition is fixed
before choosing a scale. The shooting argument must supply it. -/
def Returns (a L β E c T K α μ B : ℝ) (W k : ℕ) (γ φ : ℝ → ℝ)
    (N : ℕ) (e : Label ↪ ℕ) : Prop :=
  let U := ups γ N a L
  let S := short γ N a L
  let H := long γ φ (tail γ φ) N a L k
  ∃ p : ℕ → ℕ, Stage.Allowed S H W p ∧
    ∃ C : Join.Family e β γ (boundary S H p), FiniteEstimates a N c T K α E μ B U S H p C

/-- The smallness tests apply at all sufficiently large integer scales.
They are independent of the number of returns already made. -/
theorem from_returns
    (ha : 1 < a) (hβ : β ∈ Ioc 0 (1/2)) (hE : E = β + 1/2)
    (hγ : RegularDamping γ) (hL : 1 ≤ L)
    (hk : 1 ≤ k) (hshift : L ≤ a ^ (k-1)) (hw : Admissible γ φ a L θ k)
    (hc : 0 < c) (hT : 0 < T) (hK : 0 ≤ K) (hα : 0 < α)
    (hμ : 0 < μ) (hB : 0 ≤ B)
    (hret : ∃ᶠ N : ℕ in atTop, ∃ e : Label ↪ ℕ,
      (∀ i, freq (e i) ≤ L * Damping.Waits.freq N a i.1) ∧
      Returns a L β E c T K α μ B W k γ φ N e) :
    ∃ Q : Damping.Terminal.Approximation β E γ, Q.SparseBound φ := by
  have hpos : 0 < E := by rw [hE]; exact add_pos hβ.1 (by norm_num)
  have h := small_after_fixing (Stage.Family.of_admissible ha hw) hα hpos K T W
  obtain ⟨N,⟨e,hcap,p,hp,C,g⟩,hs,hpaid,hsmall⟩ :=
    (hret.and_eventually (tendsto_natCast_atTop_atTop.eventually h)).exists
  obtain ⟨Q,hQ,_⟩ := g.sparse hs hp hβ hE hγ hc hT hK hα hL hμ hB hk hshift hcap hpaid hsmall
  exact ⟨Q,hQ⟩

/-- The frequency family, the delay offset and the rounded indices in
this implication all come from the same choice. -/
theorem of_rounded (H : Chosen F a f g lo hi band z)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E = β + 1/2)
    (shoot : ∀ L θ : ℝ, 1 ≤ L → 0 < θ → θ < 1 →
      MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1) →
      ∀ k : ℕ, 1 ≤ k → L ≤ a ^ (k-1) → Admissible γ φ a L θ k →
      ∃ (c T K α μ B : ℝ) (W : ℕ), 0 < c ∧ 0 < T ∧ 0 ≤ K ∧ 0 < α ∧ 0 < μ ∧ 0 ≤ B ∧
        ∃ᶠ N : ℕ in atTop, ∀ e : Label ↪ ℕ,
          (∀ i, e i = Frequencies.index N (Ω a f g (factors z)) i) →
          (∀ i, freq (e i) = (Frequencies.ω N (Ω a f g (factors z)) i : ℝ)) →
          (∀ i, freq (e i) ≤ L * Damping.Waits.freq N a i.1) →
          (∀ m i, i ∈ activeAt m → freq (e i) ≤ L * Damping.Waits.freq N a (m/4)) →
          Returns a L β E c T K α μ B W k γ φ N e) :
    ∃ Q : Damping.Terminal.Approximation β E γ, Q.SparseBound φ := by
  obtain ⟨L,hL,θ,hθ,hlt,hreg,k,hk,hshift,hw,hr,_⟩ :=
    Damping.Sparse.schedule_for_chosen H hγ hφ hfin
  obtain ⟨c,T,K,α,μ,B,W,hc,hT,hK,hα,hμ,hB,hs⟩ :=
    shoot L θ hL hθ hlt hreg k hk hshift hw
  refine from_returns (W := W) H.grows hβ hE hγ hL hk hshift hw hc hT hK hα hμ hB ?_
  refine (hs.and_eventually hr).mono ?_
  rintro N ⟨hsN,_,e,he,homega,hcap,hactive⟩
  exact ⟨e,hcap,hsN e he homega hcap hactive⟩

end Kirchhoff.Unified.Join
