module

public import Kirchhoff.Cascade.Parameters
public import Kirchhoff.Cascade.BandLimit

@[expose] public section

set_option linter.concreteInstances false

/-!
# A single schedule for the frequency and passive-band estimates

The waiting rule is evaluated on the incoming and outgoing vectors of
the limiting half-stay model. The same rule then controls both the limiting
products and the physical products, for every generation cutoff. The
thresholds on the initial index can increase after fixing the rule.
-/

noncomputable section

namespace Kirchhoff.Cascade.Parameters

open Filter BandLimit BandLimit.Model Directions Products

variable {a α κ β E c : ℝ} {Ω : Label → ℝ} {K J : ℕ} {M : Model}
  {w : ℕ → ℕ} {A : Label → ℕ → ℕ → Op} {b : Label → ℕ → ℝ}

theorem Window.index [Kirchhoff.Cascade.Growth] (hw : Window K J w) (m : ℕ) : J ≤ w m := by
  have h := (Finset.mem_Icc.mp (hw m)).1
  unfold Waiting.base waitBase at h
  have h := (Nat.le_add_right _ _).trans h
  exact (Nat.le_add_right J (m/4)).trans ((Nat.le_self_pow two_ne_zero _).trans h)

/-- The crossing bound is reduced once, independently of the truncation
and the initial index, to account for each fixed matrix in a gap. -/
theorem WithWaits.pass [Kirchhoff.Cascade.Growth] (h : WithWaits a α κ β E Ω K M.U)
    (hs : M.H = Factors.hyper M.U) (hm : M.Bounds K c) :
    ∃ d : ℝ, M.Bounds K d ∧ ∃ n : ℕ → ℕ → ℕ,
      (∀ J, Window K J (n J)) ∧
      (∀ J, M.Passed K d (n J)) ∧
      (∀ J N i s, d^(2 * width K) ≤ ‖travel (M.factor (n J) i) K N i s‖) ∧
      ∀ C : ℝ, 11 ≤ C → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ J : ℕ in atTop, Waits K J (n J) ∧ Controls a α κ β E C ε Ω J := by
  obtain ⟨q, hq, hchoice⟩ := h
  obtain ⟨n, hw, hx, _, hlarge⟩ := hchoice M.incoming M.outgoing
  have hbounds := hm.mono (lt_min hm.pos hq) (min_le_left ..)
  have hpass (J : ℕ) : M.Passed K (min c q) (n J) := by
    apply Passed.mono (δ := q) _ (min_le_right ..)
    intro m t ht
    rw [hs] at ht
    exact hx J m t ht
  exact ⟨min c q, hbounds, n, hw, hpass,
    fun J => hbounds.travel_lower (hpass J), hlarge⟩

/-- Constants for the entire normalized physical band and its subproducts. -/
def BandEstimates (M : Model) (A : Label → ℕ → ℕ → Op) (b : Label → ℕ → ℝ)
    (K : ℕ) (w : ℕ → ℕ) (l B ε : ℝ) : Prop :=
  (∀ N i s,
      let P := travel (physical A w i) K N i s
      let D := cost b w K N i s
      1 ≤ D ∧ l ≤ ‖D⁻¹ • P‖ ∧
        (size K N i s ≠ 0 → ∀ e, ‖e‖ = 1 → M.Inner i s e → ‖defect (D⁻¹ • P) e‖ < ε)) ∧
  ∀ i r m, m ≤ width K → (∀ j, r ≤ j → j < r+m → j/2 ∈ bands K i) →
    ∀ s : BandSide,
      ‖|divisor (powers b w i) r m|⁻¹ • orientBand s (segment (physical A w i) r m)‖ ≤ B

/-- Estimates for the actual normalized transfers at the very same waits
used in the trial bounds. The constants and schedule come before the
uniform trial size, the error target, and the truncation. -/
theorem WithWaits.band [Kirchhoff.Cascade.Growth] (h : WithWaits a α κ β E Ω K M.U)
    (hs : M.H = Factors.hyper M.U) (hf : M.FiniteTypes K)
    (ha : M.Approximates K (signed b A))
    (hb : ∀ i r, r/2 ∈ bands K i → 1 ≤ |b i r|) :
    ∃ c B : ℝ, M.Bounds K c ∧ 1 ≤ B ∧ ∃ n : ℕ → ℕ → ℕ,
      (∀ J, Window K J (n J)) ∧ (∀ J, M.Passed K c (n J)) ∧
      ∀ C : ℝ, 11 ≤ C → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ J : ℕ in atTop, Waits K J (n J) ∧ Controls a α κ β E C ε Ω J ∧
          BandEstimates M A b K (n J) (c^(2 * width K) / 2) B ε := by
  obtain ⟨d, hd⟩ := hf.bounds
  obtain ⟨x, hx, n, hw, hp, _, he⟩ := h.pass hs hd
  obtain ⟨B, hB, L, hL⟩ := hf.uniform_subproducts b ha
  refine ⟨x, B, hx, hB, n, hw, hp, ?_⟩
  intro C hC ε hε
  obtain ⟨Q, hQ⟩ := ha.travel_estimate hf hx hε
  filter_upwards [he C hC ε hε, eventually_ge_atTop L, eventually_ge_atTop Q] with J hj hl hq
  have hn := (hw J).index
  refine ⟨hj.1, hj.2, ?_, hL (n J) (fun m => hl.trans (hn m))⟩
  intro N i s
  obtain ⟨hx, hu⟩ := hQ (n J) (fun m => hq.trans (hn m)) (hp J) N i s
  refine ⟨cost_ge_one b hb _ _ _ _, ?_, ?_⟩
  · rwa [norm_signed b] at hx
  · intro hsize e hunit hinner
    rw [← defect_signed b]
    exact hu hsize e hunit hinner

end Kirchhoff.Cascade.Parameters
