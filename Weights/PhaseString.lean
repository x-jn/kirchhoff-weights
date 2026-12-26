module

public import Weights.PhaseScalar
public import Weights.PhaseSpectralChain

@[expose] public section

/-!
# The string from the same scalar finite theorem

The cofinal scale need not be integral. Each positive target is
rounded to the nearest positive string frequency, with ties rounded
up. Displacement stability makes these indices distinct. The waits
are left at their original real scale throughout.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Cascade Cascade.Factors Coupled Unified Damping Filter Set
open Damping.Waits (ups short long Admissible)
open Stage.Restore (profileConstant profileConstant_pos)

variable {p k K : ℕ} [NeZero p] {z : Param p} {γ φ : ℝ → ℝ}
    {a f g lo hi M L β E α μ d T θ : ℝ}
    {σ : Type*} {F : Cascade.PassiveRoute.Family σ}

theorem round_targets (hw : Select.WindowBounds γ φ a f g lo hi M L k)
    (hz : Chosen F a f g lo hi K z) :
    ∀ᶠ R : ℝ in atTop, ∃ e : Label ↪ ℕ,
      (∀ i, |Kirchhoff.freq (e i) - R * Ω a f g (factors z) i| ≤ 1/2) ∧
      ∀ i, Kirchhoff.freq (e i) ≤ M * Damping.Waits.freq R a i.1 := by
  filter_upwards [hw 1,hz.displaced zero_le_one] with R hR hd
  let t := fun i => R * Ω a f g (factors z) i
  have ht := hR.2 p _ hz.box_mem t t (fun i => by simp [t]) (fun i => by simp)
  let u := fun i => ⌊t i - 1/2⌋₊
  have herr (i) : |Kirchhoff.freq (u i) - t i| ≤ 1/2 := by
    have hi := (ht.1 i).1
    have hx := Nat.floor_le (show 0 ≤ t i - 1/2 by linarith)
    have hy := Nat.lt_floor_add_one (t i - 1/2)
    unfold Kirchhoff.freq u
    rw [abs_le]
    constructor <;> linarith
  let v := fun i => Kirchhoff.freq (u i)
  have hv (i) : |v i-t i| ≤ 1 := (herr i).trans (by norm_num)
  have hu : Function.Injective u :=
    fun _ _ he => (hd v hv).1 (congrArg Kirchhoff.freq he)
  have hb := hR.2 p _ hz.box_mem v v hv (fun i => by simp)
  exact ⟨⟨u,hu⟩,herr,fun i => (hb.1 i).2.1⟩

theorem scalar_string_precise (hγ : RegularDamping γ)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E = β + 1/2) (hα : 0 < α) (hμ : 0 < μ)
    (hd : 0 < d) (hT : 0 < T) (hM : 1 ≤ M)
    (hk : 1 ≤ k) (hshift : M ≤ a ^ (k-1)) (had : Admissible γ φ a M θ k)
    (hw : Select.WindowBounds γ φ a f g lo hi M L k) (hz : Chosen F a f g lo hi K z)
    (hb : ScalarConstruction γ φ a M β E α μ d T K k (Ω a f g (factors z)))
    {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) :
    ∃ Q : Damping.Terminal.Approximation β E γ, Q.SparseBound φ ∧
      (∀ N, Q.finish N ≤ τ) ∧ ∀ᶠ N in atTop, ∀ t ∈ Icc 0 (Q.finish N),
        E - δ ≤ Kirchhoff.modalEnergy β (Q.X N) (Q.V N) t := by
  have hp : 0 < E := by rw [hE]; exact add_pos hβ.1 (by norm_num : (0:ℝ) < 1/2)
  have ht := Join.small_after_fixing (Stage.Family.of_admissible hz.grows had)
    hα hp (profileConstant a M β E) T (width K)
  have hf := Stage.Family.of_admissible hz.grows had
  have hu := hf.total_tendsto.const_mul (Stage.count (width K))
  rw [mul_zero] at hu
  have hclk := hu.const_mul T
  have hpay := hu.const_mul (4 * Damping.Arcs.ceiling (profileConstant a M β E) * T)
  rw [mul_zero] at hclk hpay
  obtain ⟨R,hmake,⟨e,he,hcap⟩,⟨hs,hpaid,hsmall⟩,hclock,hdecay⟩ :=
    (hb.and_eventually ((round_targets hw hz).and (ht.and
      ((hclk.eventually_le_const hτ).and (hpay.eventually_le_const hδ))))).exists
  obtain ⟨out,ho,C,g⟩ := hmake (carrier e) (fun i => (he i).trans (by norm_num))
  have hg : Join.FiniteEstimates (e := e) (β := β) (γ := γ)
      a R d T (profileConstant a M β E) α E μ 4
      (ups γ R a M) (short γ R a M) (long γ φ (Damping.Waits.tail γ φ) R a M k) out C := by
    refine ⟨fun n => (g n).initial,fun n => (g n).durations,fun n => (g n).units,
      fun n => (g n).windows,fun n => (g n).passive_nodes,?_⟩
    intro i hi hne
    exact Eventually.of_forall fun n => (g n).prepared i hi hne
  obtain ⟨Q,hQ,hDur,hX,hV⟩ := hg.sparse hs ho hβ hE hγ hd hT (profileConstant_pos hz.grows M β E).le
    hα hM hμ (by norm_num) hk hshift hcap hpaid hsmall
  have hfinish (N : ℕ) : Q.finish N = Duration.start (C N).step
      (Join.boundary (short γ R a M) (long γ φ (Damping.Waits.tail γ φ) R a M k) out N) := by
    rw [Damping.Terminal.Approximation.finish,hDur]
    exact Join.start_spans (Join.boundary_zero ..) le_rfl
  refine ⟨Q,hQ,fun N => (hfinish N).trans_le (((g N).end_upper hs ho hT).trans hclock),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN t ht
  rw [hfinish N] at ht
  rw [hX,hV,Join.total]
  have hmono := (C N).motion.solves.energy_antitoneOn ordConnected_Icc
    (fun i _ => mul_nonneg (Real.sqrt_nonneg β)
      (hγ.2.1 (Kirchhoff.freq (e i)) (by unfold Kirchhoff.freq; positivity)))
    ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2
  have hcost := ((g N).loss_upper hs ho (profileConstant_pos hz.grows M β E).le hT).trans hdecay
  linarith only [hmono,(g N).endpoint hN,hcost]

theorem scalar_string (hγ : RegularDamping γ)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E = β + 1/2) (hα : 0 < α) (hμ : 0 < μ)
    (hd : 0 < d) (hT : 0 < T) (hM : 1 ≤ M)
    (hk : 1 ≤ k) (hshift : M ≤ a ^ (k-1)) (had : Admissible γ φ a M θ k)
    (hw : Select.WindowBounds γ φ a f g lo hi M L k) (hz : Chosen F a f g lo hi K z)
    (hb : ScalarConstruction γ φ a M β E α μ d T K k (Ω a f g (factors z))) :
    ∃ Q : Damping.Terminal.Approximation β E γ, Q.SparseBound φ := by
  obtain ⟨Q,hQ,_⟩ := scalar_string_precise hγ hβ hE hα hμ hd hT hM hk hshift had hw hz hb
    zero_lt_one zero_lt_one
  exact ⟨Q,hQ⟩

theorem scalar_strong (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E = β + 1/2) (hα : 0 < α) (hμ : 0 < μ)
    (hd : 0 < d) (hT : 0 < T) (hM : 1 ≤ M)
    (hk : 1 ≤ k) (hshift : M ≤ a ^ (k-1)) (had : Admissible γ φ a M θ k)
    (hw : Select.WindowBounds γ φ a f g lo hi M L k) (hz : Chosen F a f g lo hi K z)
    (hb : ScalarConstruction γ φ a M β E α μ d T K k (Ω a f g (factors z))) :
    ∃ Q : Damping.Terminal.Approximation β E γ, ∃ S : Q.Trajectory, S.StrongConclusion φ := by
  obtain ⟨Q,hQ⟩ := scalar_string hγ hβ hE hα hμ hd hT hM hk hshift had hw hz hb
  exact ⟨Q,Q.strong hγ hφ hfin hQ⟩

end Kirchhoff.Weights.Phase.Atomic
