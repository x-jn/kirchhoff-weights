module

public import Damping.FrictionEndpoint
public import Damping.TerminalResult

@[expose] public section

/-!
# Constant friction from the finite damped prefixes

The input concerns finite-dimensional motions and their initial
envelope. Its compactness, escape, and physical realization conclusions
are invoked for the very same extracted trajectory.
-/

noncomputable section
open Set Filter MeasureTheory Kirchhoff
open scoped Topology

namespace Damping.Friction

open Damping.String Damping.Terminal

variable {β E ε δ : ℝ}

/-- The logarithmic weight chosen at σ = 0 satisfies all three
hypotheses of the finite side for every positive constant damping. -/
theorem constant_criteria (hd : 0 < δ) :
    RegularDamping (fun _ => δ) ∧ Weight (LogWeights.weight 0) ∧
      Converges (fun _ => δ) (LogWeights.weight 0) := by
  have hg : Powers.power δ 0 = (fun _ => δ) := by funext t; simp [Powers.power]
  rw [← hg]
  exact ⟨⟨Powers.power_mono hd.le le_rfl,
    fun _ hx => Powers.power_nonneg hd.le 0 hx, 1/2, by norm_num,
    Powers.subcritical_quotient hd.le le_rfl (by norm_num)⟩,
    ⟨LogWeights.weight_mono (by norm_num), fun _ hx => LogWeights.weight_nonneg hx⟩,
    LogWeights.weight_dini hd le_rfl (by norm_num)⟩

/-- Take a *single* subsequence. In particular no application of the
existential spectral conclusion loses the tail information. -/
theorem normalized_of_prefixes (P : Approximation β E (fun _ => δ))
    (hm : P.Moments (LogWeights.weight 0)) :
    NormalizedBreakdown δ := by
  obtain ⟨S⟩ := P.extract
  obtain ⟨c,hc,hp⟩ := S.escape
  have ha : RapidOn S.time (positiveModes (unweight S.displacement)) :=
    S.normalized.rapidX.div_freq
  have hb : RapidOn S.time (positiveModes (Damping.String.slots S.speed)) :=
    S.normalized.rapidV
  obtain ⟨hn,hl⟩ := S.solves.terminal_of_escape ha hb hc
    (hp.congr (Eventually.of_forall (freq_mul_unweight S.displacement))
      (Eventually.of_forall fun _ _ => rfl))
  exact ⟨_,_,S.time,_,_,S.allWeights hm,S.solves,hl,hn⟩

theorem normalized_of_sparse_prefixes (hd : 0 < δ)
    (P : Approximation β E (fun _ => δ)) (hb : P.SparseBound (LogWeights.weight 0)) :
    NormalizedBreakdown δ := by
  obtain ⟨hγ,hφ,hfin⟩ := constant_criteria hd
  exact normalized_of_prefixes P (hb.moments hγ hφ hfin)

/-- The strong-solution form of the corollary from the finite prefix
construction. No solution or limiting initial data are assumed. -/
theorem strong_corollary_of_prefixes
    (h : ∀ δ : ℝ, 0 < δ → ∃ β E : ℝ, ∃ P : Approximation β E (fun _ => δ),
      P.SparseBound (LogWeights.weight 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ (x y : StringSpace) (T : ℝ) (w : ℝ → ℝ → ℝ)
        (U : ℝ → StringSpace) (P Q : ℝ → ℝ → StringSpace),
      0 < T ∧
      (∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r → ExpDomain s r x ∧ ExpDomain s r y) ∧
      (∀ q : ℝ, 0 ≤ q → (∃ a, Dirichlet.Power q x a) ∧ (∃ b, Dirichlet.Power q y b)) ∧
      ClassicalString ε T w (initialField (sineCoord x)) (initialField (sineCoord y)) ∧
      IsStrong ε (Ico 0 T) x y U ∧
      (∀ t ∈ Ico 0 T, U t =ᵐ[stringMeasure] w t ∧
        derivWithin U (Ico 0 T) t =ᵐ[stringMeasure] velocity w t) ∧
      (∀ t ∈ Ico 0 T, Dirichlet.PowerFamily (w t) (P t) ∧
        Dirichlet.PowerFamily (velocity w t) (Q t)) ∧
      (∀ b : ℝ, 0 < b →
        Tendsto (fun t => ‖P t (1/2 + b)‖^2 + ‖Q t b‖^2) (𝓝[<] T) atTop) ∧
      ¬ Dirichlet.HasGraphTrace T P Q ∧
      ¬ ∃ W, IsStrong ε (Ici 0) x y W := by
  have hm (δ : ℝ) (hd : 0 < δ) : NormalizedBreakdown δ := by
    obtain ⟨β,E,P,hP⟩ := h δ hd
    exact normalized_of_sparse_prefixes hd P hP
  intro ε he
  obtain ⟨x,y,T,w,hxy,hn,hg⟩ := for_each_epsilon hm ε he
  obtain ⟨U,hU,hr⟩ := hxy.strong
  obtain ⟨P,Q,hPQ,hnt,hl⟩ := hxy.graph_limits hn
  exact ⟨x,y,T,w,U,P,Q,hxy.positive,hxy.exponential,hxy.smooth,hxy.classical,
    hU,hr,hPQ,hl,hnt,hg⟩

end Damping.Friction
