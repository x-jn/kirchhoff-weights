module

public import Kirchhoff.Analysis.TrialBlowup
public import Kirchhoff.Cascade.MatchedTable
public import Kirchhoff.Cascade.Parameters

@[expose] public section

set_option linter.concreteInstances false

/-!
# Choosing the schedule before solving the finite systems

The chronological tests determine a single waiting rule. The scale, waits
and all rounding estimates are then fixed before the truncation size is
introduced. The remaining finite-dimensional estimates concern every trial
in a compact box. Brouwer supplies the actual matched tables.
-/

noncomputable section

namespace Kirchhoff.Cascade.Parameters

open Set Filter Elliptic Factors Gluing Trial Frequencies

variable {a α κ β E L U : ℝ} {Ω : Label → ℝ} {K : ℕ} {V : Label → ℕ → Op Phase}

/-- The thresholds for the physical time estimates and the finite matching
estimates can both be imposed after fixing the direction tests and before
choosing the common waiting counts. No continuity of the resulting sequence
of finite fixed points is needed. -/
theorem WithWaits.strengthened [Kirchhoff.Cascade.Growth] [Speed a] (schedule : WithWaits a α κ β E Ω K V)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1) (ha : 1 < a) (hα : 0 < α)
    (hL : 0 < L) (hU : 0 < U) (hΩ : ∀ i : Label, L * a^i.1 ≤ Ω i ∧ Ω i ≤ U * a^i.1)
    (solve : ∀ γ : ℝ, 0 < γ →
      ∃ (v : Incoming Phase) (z : Outgoing Phase) (C ε l u : ℝ),
        11 ≤ C ∧ 0 < ε ∧ 0 < l ∧ l ≤ u ∧
        ∀ᶠ J : ℕ in atTop, ∀ (S : ℕ) (w : ℕ → ℕ), Real.exp (4 * κ * J) ≤ S →
          ∀ h : Admissible S Ω,
          (∀ j i, |ρ S Ω a j i - Ω i / a ^ j| < ε * δ κ J j ^ 2) →
          Waits K J w → Controls a α κ β E C ε Ω J →
          (∀ m, ∀ t ∈ waitingTests K (hyper V) m,
            Crosses γ (fun m t => V t.1 m) v z w m t) →
          (∀ N m, ∀ t ∈ finiteTests K N (hyper V) m,
            Crosses γ (fun m t => V t.1 m) v z w m t) →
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
  obtain ⟨γ, hγ, choose⟩ := schedule.realize
  obtain ⟨v, z, C, ε, l, u, hC, hε, hl, hlu, hsolve⟩ := solve γ hγ
  have hterminal := ArcTable.eventually_rounded hβ hE ha hL hU hα hl hlu (2 * (2*K+1))
  obtain ⟨Jmin, hmin⟩ := eventually_atTop.1 (hsolve.and hterminal)
  obtain ⟨J, S, w, hJ, hS, h, hr, hw, hcontrols, hcross, hfinite⟩ :=
    choose v z C hC ε hε Jmin
  obtain ⟨hlocal, hlimit⟩ := hmin J hJ
  refine hlimit w (fun m => Finset.mem_Icc.mp (hw.window m)) S Ω h hΩ ?_
  intro N hN
  obtain ⟨D, time, c, hne, hR, ht, hu, hactive, hprop, hstep⟩ :=
    hlocal S w hS h hr hw hcontrols hcross hfinite N hN
  exact ArcTable.exists_fits hN hne hR ht hu hactive hprop hstep

end Kirchhoff.Cascade.Parameters
