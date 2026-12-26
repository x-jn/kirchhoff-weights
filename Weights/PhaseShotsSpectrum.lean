module

public import Weights.PhaseShotsKnown
public import Unified.SelectSpectrum

@[expose] public section

/-!
# All frequencies in the chosen windows

For each large scale the frequency box covers every displacement in
the given windows. It gives the estimates on all labels, including
those first appearing arbitrarily late. The infinite schedule returned
here may depend on the frequency family.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.History

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors
open Unified Unified.Stage Unified.Select
open Weights.CutReference Weights.Coupled Modal.Mark
open Forecast (Parameter Orbit)
open Metric Filter Set
open Damping.Waits (short long Admissible)

variable {σ : Type} {p k : ℕ} [NeZero p] [NeZero k]
    {a f g R β α μ E d T : ℝ} {γ : ℝ → ℝ} {idx : Modes}
    {V S H : ℕ → ℝ} {M K : ℕ} {b : Levels}
    {θ δ ν D Z W L B F J Y ρ τ : ℝ} {𝒱 : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {u : Key → ℝ} {P : CutAssembly.System a f g β E y u}
    {m : MovingMarks β E B₀ 𝒱 y u} {X : Four m P} {z : Param k}
    {Q : Set Parameter} {q : Passive.Constants} {A : ℕ → Parameter → Orbit Label}


theorem all_labels
    (h : Known X K z b θ μ δ ν α D Z R V S H B F W J Y q ρ τ γ)
    {ω : Label → ℝ} (hw : ∀ i, |ω i - R * Ω a f g (factors z) i| ≤ D)
    (i : Label) :
    0 < ω i ∧ F⁻¹ * Damping.Waits.freq R a i.1 ≤ ω i ∧
    ω i ≤ B * Damping.Waits.freq R a i.1 ∧ 0 ≤ γ (ω i) ∧ 1 + γ (ω i) ≤ V i.1 := by
  have he := h.boxes ω hw (introEdge i)
  have hi : i ∈ Restore.support (introEdge i + 1) :=
    Restore.mem_support.mpr (Nat.lt_succ_self _)
  exact ⟨he.pos i hi,(inv_mul_le_iff₀ (zero_lt_one.trans_le he.dual)).mpr (he.lo i hi),
    he.hi i hi,he.sign i hi,he.drag i hi i.1 (he.hi i hi)⟩

/-- The invariant at a positive stage and a single physical correction
on any protected proposal. All numerical selector inputs have already
been fixed. -/
def Continues (σ : Type) (p : ℕ) [NeZero p] (X : Four m P) (K : ℕ) (z : Param k)
    (b : Levels) (θ μ δ ν α Z W J Y ρ d T R : ℝ) (V S H : ℕ → ℝ)
    (q : Passive.Constants) (γ : ℝ → ℝ) (idx : Modes) : Prop :=
  ∃ G : ∀ (M : ℕ) (e : ℕ → ℕ) (tag : ℕ → σ),
      OrbitShot p a R β α μ E d T γ S H idx (M+1) e tag → Prop,
    (∀ M e tag y, G M e tag y → Adequate q Y V K
      (.solved e tag y : History σ p a R β α μ E d T γ S H idx (M+1))) ∧
    Solver X K z b θ δ ν Z W (J*J) Y V q (closedBall (β,E) ρ)
      (Forecast.Native.physical m a f g (carrier idx) R) (afterShot G)

theorem Continues.prefix
    (hc : Continues σ p X K z b θ μ δ ν α Z W J Y ρ d T R V S H q γ idx)
    (h : Known X K z b θ μ δ ν α D Z R V S H B F W J Y q ρ τ γ)
    (hw : ∀ i, |carrier idx i - R * Ω a f g (factors z) i| ≤ D) :
    PrefixShots σ p a R β α μ E d T (width K) γ S H idx := by
  obtain ⟨G,ha,hs⟩ := hc
  exact shoot_known h hw G ha hs

def Chains (a R β α μ E d T B : ℝ) (K : ℕ) (V S H : ℕ → ℝ)
    (γ : ℝ → ℝ) (ω : Label → ℝ) : Prop :=
  ∃ out, Allowed S H (width K) out ∧
    ∃ C : ∀ N, Join.Chain β ω (fun i => Real.sqrt β * γ (ω i)) (Join.boundary S H out N),
      ∀ N, ChainBounds a R d T (Restore.profileConstant a B β E) α E μ V S H out N (C N)

theorem physical {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}
    (h : Stage.Family a 𝒰 𝒮 ℋ) (hβ : β ∈ Ioc 0 (1/2))
    (hB : 1 ≤ B) (hF : 0 < F) (hα : 0 < α) :
    ∀ᶠ R : ℝ in atTop, ∀ ω : Label → ℝ,
      Known X K z b θ μ δ ν α D Z R (𝒰 R) (𝒮 R) (ℋ R) B F W J Y q ρ τ γ →
      (∀ i, |ω i - R * Ω a f g (factors z) i| ≤ D) →
      Continues σ p X K z b θ μ δ ν α Z W J Y ρ d T R (𝒰 R) (𝒮 R) (ℋ R) q γ ω →
      Chains a R β α μ E d T B K (𝒰 R) (𝒮 R) (ℋ R) γ ω := by
  have hs := prefix_chain_bounds (σ := σ) (p := p) (E := E) (μ := μ)
    (d := d) (T := T) (W := width K) (γ := γ) h hβ hB (inv_pos.mpr hF) hα
  filter_upwards [hs] with R hR
  intro ω hk hw hc
  have ht := all_labels hk hw
  exact hR ω (fun i => (ht i).2.1) (fun i => (ht i).2.2.1)
    (fun i => (ht i).2.2.2) (hc.prefix hk hw)

variable {φ : ℝ → ℝ} {N k₀ : ℕ} {e : Label ↪ ℕ}

theorem Chains.returns
    (h : Chains a N β α μ E d T B K (Damping.Waits.ups γ N a B)
      (short γ N a B) (long γ φ (Damping.Waits.tail γ φ) N a B k₀) γ (carrier e)) :
    Join.Returns a B β E d T (Restore.profileConstant a B β E) α μ 4 (width K) k₀ γ φ N e := by
  obtain ⟨out,ho,C,hC⟩ := h
  refine ⟨out,ho,C,fun n => (hC n).initial,fun n => (hC n).durations,fun n => (hC n).units,
    fun n => (hC n).windows,fun n => (hC n).passive_nodes,?_⟩
  intro i hi hne
  exact Eventually.of_forall fun n => (hC n).prepared i hi hne

end Kirchhoff.Weights.Phase.History
