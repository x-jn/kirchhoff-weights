module

public import Kirchhoff.Analysis.ScheduledBlowup
public import Kirchhoff.Cascade.BandSchedule

@[expose] public section

set_option linter.concreteInstances false

/-!
# Joint use of physical passive bands and finite updates

The signed half-stay limits determine the incoming vectors and outgoing
covectors. A common chronology controls every physical band and every cut.
Only after this choice do we take a large initial index, fix the integer
scale and solve for the finite tables.
-/

noncomputable section

namespace Kirchhoff.Cascade.Parameters

open Set Filter Gluing Trial Frequencies BandLimit BandLimit.Model

variable {a α κ β E L U : ℝ} {Ω : Label → ℝ} {K : ℕ} {M : Model}
  {A : Label → ℕ → ℕ → Directions.Op} {b : Label → ℕ → ℝ}

/-- The normalized-product estimates are available on the very schedule
used in the finite trial solve. The lower constant and the subproduct
upper constant are independent of the size of the truncation. -/
theorem WithWaits.strengthened_of_band [Kirchhoff.Cascade.Growth] [Speed a] (schedule : WithWaits a α κ β E Ω K M.U)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1) (ha : 1 < a) (hα : 0 < α)
    (hL : 0 < L) (hU : 0 < U) (hΩ : ∀ i : Label, L * a^i.1 ≤ Ω i ∧ Ω i ≤ U * a^i.1)
    (hs : M.H = Factors.hyper M.U) (hf : M.FiniteTypes K)
    (hap : M.Approximates K (signed b A))
    (hb : ∀ i r, r/2 ∈ bands K i → 1 ≤ |b i r|)
    (solve : ∀ γ B : ℝ, M.Bounds K γ → 1 ≤ B →
      ∃ C ε l u : ℝ, 11 ≤ C ∧ 0 < ε ∧ 0 < l ∧ l ≤ u ∧
        ∀ᶠ J : ℕ in atTop, ∀ (S : ℕ) (w : ℕ → ℕ), Real.exp (4 * κ * J) ≤ S →
          ∀ h : Admissible S Ω,
          (∀ j i, |ρ S Ω a j i - Ω i / a ^ j| < ε * δ κ J j ^ 2) →
          Waits K J w → Controls a α κ β E C ε Ω J →
          M.Passed K γ w → BandEstimates M A b K w (γ^(2 * width K) / 2) B ε →
          ∀ N, 0 < N → ∃ (D : Data N w Pair) (time : Table N w Pair → Node N w → ℝ)
            (c : Table N w Pair → Table N w Pair),
            D.box.Nonempty ∧ D.R = Cascade.R α J ∧
            (∀ s t, Step s t → ContinuousOn (fun x => time x s) D.box) ∧
            ContinuousOn c D.box ∧
            (∀ x ∈ D.box, ActiveBounds D (c x)) ∧
            (∀ x ∈ D.box, PropagationBounds D (c x)
              (trialTransfer β E (fun i => freq (h.embedding i.val))
                (fun j => S * a^j) time x)) ∧
            (∀ x ∈ D.box, ∀ s t, Step s t → StepControl β E l u
              (fun i => freq (h.embedding i.val)) (fun j => S * a^j) x (c x) s t (time x s))) :
    GevreyStrengthened β E := by
  obtain ⟨γ, B, hγ, hB, n, hw, hp, hlarge⟩ := schedule.band hs hf hap hb
  obtain ⟨C, ε, l, u, hC, hε, hl, hlu, hsolve⟩ := solve γ B hγ hB
  have hterminal := ArcTable.eventually_rounded hβ hE ha hL hU hα hl hlu (2 * (2*K+1))
  obtain ⟨J, hlocal, hlimit, hwaits, hcontrols, hband⟩ :=
    (hsolve.and (hterminal.and (hlarge C hC ε hε))).exists
  refine hlimit (n J) (fun m => Finset.mem_Icc.mp (hw J m)) (scale κ J) Ω
    hcontrols.scale_admissible hΩ ?_
  intro N hN
  obtain ⟨D, time, c, hne, hR, ht, hu, hactive, hprop, hstep⟩ :=
    hlocal (scale κ J) (n J) (scale_ge κ J) hcontrols.scale_admissible hcontrols.scale_error
      hwaits hcontrols (hp J) hband N hN
  exact ArcTable.exists_fits hN hne hR ht hu hactive hprop hstep

end Kirchhoff.Cascade.Parameters
