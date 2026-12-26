module

public import Weights.PhaseShots

@[expose] public section

/-!
# Uniform scale bounds for shots with prescribed finite prefixes

The same constants as in the restoration argument work when the
unused tail of the count array is not chosen until a later stage.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase

open Cascade Filter Set Damping
open Cascade.Factors Weights.Coupled Unified Unified.Stage
open Unified.Stage.Restore (profileConstant profileConstant_pos small_moment)
open Damping.Waits (short long Admissible)

variable {σ : Type} {p : ℕ} [NeZero p] {a L β α μ E d T c : ℝ}
    {γ φ : ℝ → ℝ} {W : ℕ}

theorem prefix_chain_bounds {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} (h : Stage.Family a 𝒰 𝒮 ℋ)
    (hβ : β ∈ Ioc 0 (1/2)) (hL : 1 ≤ L) (hc : 0 < c) (hα : 0 < α) :
    ∀ᶠ R : ℝ in atTop, ∀ e : Modes,
      (∀ l, c * Damping.Waits.freq R a l.1 ≤ carrier e l) →
      (∀ l, carrier e l ≤ L * Damping.Waits.freq R a l.1) →
      (∀ l, 0 ≤ γ (carrier e l) ∧ 1 + γ (carrier e l) ≤ 𝒰 R l.1) →
      PrefixShots σ p a R β α μ E d T W γ (𝒮 R) (ℋ R) e →
      ∃ out, Allowed (𝒮 R) (ℋ R) W out ∧
        ∃ C : ∀ N, Join.Chain β (carrier e) (drag β γ e) (Join.boundary (𝒮 R) (ℋ R) out N),
          ∀ N, ChainBounds a R d T (profileConstant a L β E) α E μ
            (𝒰 R) (𝒮 R) (ℋ R) out N (C N) := by
  let K := profileConstant a L β E
  have ha : a ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : (L*a)^2 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have h₁ : L*a ≤ K := (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hL h.growth.le)
    (by decide : (2 : ℕ) ≠ 0)).trans h₂
  have hb : β ≤ 1 := hβ.2.trans (by norm_num)
  have hβ' : β ≤ K := hb.trans (h.growth.le.trans ha)
  have hE : E ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hl : 1 ≤ K*β := by
    have hinv : β⁻¹ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    exact (inv_mul_cancel₀ hβ.1.ne').symm.trans_le (mul_le_mul_of_nonneg_right hinv hβ.1.le)
  filter_upwards [h.schedules,h.total_tendsto.eventually_le_const zero_lt_one,
    h.total_tendsto.eventually_le_const hc,eventually_ge_atTop L,
    small_moment h hα (profileConstant_pos h.growth L β E) T] with R hw ht ht' hR hm
  intro e hlo hhi hg hs
  refine hs.chains hw ht hβ.1 hβ' hl hE ha (zero_le_one.trans hL)
    hR h₁ h₂
    (fun i => (mul_pos hc (Damping.Waits.freq_pos hw.rpos hw.apos _)).trans_le (hlo i)) hhi ?_ hm
  intro l
  have hu := Damping.Waits.scaled_damping_le hb (hg l).1 (hg l).2
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (hg l).1,hu.trans ?_,hu⟩
  exact ((div_le_iff₀ (Damping.Waits.freq_pos hw.rpos hw.apos _)).mp
    ((hw.err_le l.1).trans ht')).trans (hlo l)

theorem prefix_estimates {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} (h : Stage.Family a 𝒰 𝒮 ℋ)
    (hβ : β ∈ Ioc 0 (1/2)) (hL : 1 ≤ L) (hc : 0 < c) (hα : 0 < α) :
    ∀ᶠ R : ℝ in atTop, ∀ e : Label ↪ ℕ,
      (∀ l, c * Damping.Waits.freq R a l.1 ≤ Kirchhoff.freq (e l)) →
      (∀ l, Kirchhoff.freq (e l) ≤ L * Damping.Waits.freq R a l.1) →
      (∀ l, 0 ≤ γ (Kirchhoff.freq (e l)) ∧ 1 + γ (Kirchhoff.freq (e l)) ≤ 𝒰 R l.1) →
      PrefixShots σ p a R β α μ E d T W γ (𝒮 R) (ℋ R) e →
      ∃ out, Allowed (𝒮 R) (ℋ R) W out ∧
        ∃ C : Join.Family e β γ (Join.boundary (𝒮 R) (ℋ R) out),
          Join.FiniteEstimates a R d T (profileConstant a L β E) α E μ 4
            (𝒰 R) (𝒮 R) (ℋ R) out C := by
  have hr := prefix_chain_bounds (σ := σ) (p := p) (E := E) (μ := μ)
    (d := d) (T := T) (W := W) (γ := γ) h hβ hL hc hα
  filter_upwards [hr] with R hR
  intro e hlo hhi hg hs
  obtain ⟨out,ho,C,hC⟩ := hR e hlo hhi hg hs
  refine ⟨out,ho,C,fun N => (hC N).initial,fun N => (hC N).durations,fun N => (hC N).units,
    fun N => (hC N).windows,fun N => (hC N).passive_nodes,?_⟩
  intro i hi hne
  exact Eventually.of_forall fun N => (hC N).prepared i hi hne

variable {period k band : ℕ} [NeZero period] {f g lo hi θ : ℝ}
    {ι : Type*} {F : Cascade.PassiveRoute.Family ι} {z : Param period}

/-- The lower spectral bound needed by the profile follows from the
same rounding as the forcing, uniformly over all labels. -/
theorem prefix_returns (H : Chosen F a f g lo hi band z) (hγ : RegularDamping γ)
    (hβ : β ∈ Ioc 0 (1/2)) (hL : 1 ≤ L) (hα : 0 < α)
    (hw : Admissible γ φ a L θ k) :
    ∀ᶠ N : ℕ in atTop, ∀ e : Label ↪ ℕ,
      (∀ i, Kirchhoff.freq (e i) = (Frequencies.ω N (Ω a f g (factors z)) i : ℝ)) →
      (∀ i, Kirchhoff.freq (e i) ≤ L * Damping.Waits.freq N a i.1) →
      PrefixShots σ p a N β α μ E d T W γ (short γ N a L)
        (long γ φ (Damping.Waits.tail γ φ) N a L k) e →
      Join.Returns a L β E d T (profileConstant a L β E) α μ 4 W k γ φ N e := by
  have hs := Stage.Family.of_admissible H.grows hw
  have ht : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hc : 0 < f*lo/2 := half_pos (mul_pos H.lower H.low)
  have hf := prefix_estimates (σ := σ) (p := p) (γ := γ) (μ := μ) (E := E)
    (d := d) (T := T) (W := W) hs hβ hL hc hα
  filter_upwards [ht.eventually hf,H.admissible,
    ht.eventually (H.displaced (by norm_num : 0 ≤ (1:ℝ)/2))] with N hN hr hd
  intro e he hcap hy
  have hl := hd (fun i => Kirchhoff.freq (e i)) (fun i => by rw [he]; exact hr.rounding i)
  refine hN e (fun i => (hl.2.2.1 i).1) hcap ?_ hy
  intro i
  have hp : 0 ≤ Kirchhoff.freq (e i) := by unfold Kirchhoff.freq; positivity
  exact ⟨hγ.2.1 _ hp,add_le_add le_rfl (hγ.1 hp (hp.trans (hcap i)) (hcap i))⟩

/-- The finite-box shooting statement suffices for a single
approximation with its simultaneous sparse initial bound. -/
theorem of_prefix_shots (σ : Type) (p : ℕ) [NeZero p]
    (H : Chosen F a f g lo hi band z)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E = β + 1/2)
    (shoot : ∀ L θ : ℝ, 1 ≤ L → 0 < θ → θ < 1 →
      MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1) →
      ∀ k : ℕ, 1 ≤ k → L ≤ a ^ (k-1) → Admissible γ φ a L θ k →
      ∃ (d T α μ : ℝ) (W : ℕ), 0 < d ∧ 0 < T ∧ 0 < α ∧ 0 < μ ∧
        ∃ᶠ N : ℕ in atTop, ∀ e : Label ↪ ℕ,
          (∀ i, e i = Frequencies.index N (Ω a f g (factors z)) i) →
          (∀ i, Kirchhoff.freq (e i) = (Frequencies.ω N (Ω a f g (factors z)) i : ℝ)) →
          (∀ i, Kirchhoff.freq (e i) ≤ L * Damping.Waits.freq N a i.1) →
          (∀ m i, i ∈ activeAt m → Kirchhoff.freq (e i) ≤ L * Damping.Waits.freq N a (m/4)) →
          PrefixShots σ p a N β α μ E d T W γ (short γ N a L)
            (long γ φ (Damping.Waits.tail γ φ) N a L k) e) :
    ∃ Q : Damping.Terminal.Approximation β E γ, Q.SparseBound φ := by
  apply Join.of_rounded H hγ hφ hfin hβ hE
  intro L θ hL hθ hlt hreg k hk hshift hw
  obtain ⟨d,T,α,μ,W,hd,hT,hα,hμ,hs⟩ := shoot L θ hL hθ hlt hreg k hk hshift hw
  refine ⟨d,T,profileConstant a L β E,α,μ,4,W,hd,hT,
    (profileConstant_pos H.grows L β E).le,hα,hμ,by norm_num,?_⟩
  have hr := prefix_returns (σ := σ) (p := p) (E := E) (μ := μ) (d := d) (T := T)
    (W := W) H hγ hβ hL hα hw
  refine (hs.and_eventually hr).mono ?_
  rintro N ⟨hsN,hN⟩ e he hω hcap hactive
  exact hN e hω hcap (hsN e he hω hcap hactive)

end Kirchhoff.Weights.Phase
