module

public import Unified.SelectFamily
public import Weights.PhaseAdvance

@[expose] public section

/-!
# A single choice of band constants for preparation and selection

The old path estimate and the test threshold come from the same
preparation theorem. The scale threshold is taken only after fixing
the entire waiting family and the allowed displacement.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.Factors Cascade.PassiveRoute Weights.Phase Filter
open Forecast (Parameter)

variable {r : HalfStay.Route} {K M p : ℕ} [NeZero p] {F : Models} {q₀ : Parameter}
    {a f g A C q η B q' d ξ D R θ μ δ α c G H₀ Z : ℝ} {z : Values p}
    {V S H : ℕ → ℝ} {e : ℕ → ℕ} {U : Label → ℕ → Op}

/-- The stage-independent inputs to the choice and the subsequent
perturbation estimate at a single scale. -/
structure Ready (r : HalfStay.Route) (K : ℕ) (F : Models) (q₀ : Parameter)
    (a f g : ℝ) (z : Values p) (A η ξ R D B q' G c θ μ δ α H₀ Z : ℝ)
    (V S H : ℕ → ℝ) : Prop where
  clock : Stage.Schedule a R V S H
  available : Available r K F q₀ a f g z A η ξ R D S H
  loss : Budgeted η (Weights.Phase.budget a R α V S H K A H₀ Z)
  regular : UniformBands r S H K B q' δ A η G c θ μ

/-- The constraints hold at every later scale and every stage. In
particular the same η controls the perturbation of old tests, the
selection of new ones, and both growth estimates for passive bands. -/
def Uniform (r : HalfStay.Route) (K : ℕ) (F : Models) (q₀ : Parameter)
    (a f g : ℝ) (z : Values p) (B q' : ℝ) : Prop :=
  ∃ A η ξ G c H₀ : ℝ, 1 ≤ A ∧ 0 < η ∧ η < 1 ∧ 0 < ξ ∧ 1 ≤ G ∧
    0 < c ∧ 1 ≤ H₀ ∧ EndpointBounds r K H₀ ∧ Adjacent r K η ∧
    ∀ θ μ : ℝ, 0 < θ → 0 < μ → PreparationRate r μ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ α D Z : ℝ, 0 < α → 0 ≤ D → 0 ≤ Z →
      ∀ (𝒱 𝒮 ℋ : ℝ → ℕ → ℝ), Stage.Family a 𝒱 𝒮 ℋ →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀,
        Ready r K F q₀ a f g z A η ξ R D B q' G c θ μ δ α H₀ Z (𝒱 R) (𝒮 R) (ℋ R)

theorem uniform (hr : Prepared r K) (hK : 1 ≤ K)
    (hd : 0 < d) (hc : 0 < C) (hq : 0 ≤ q) (hu : q < 1)
    (ht : ∀ i m, m ∈ bands K i → OnTemplate F q₀ (datum r a f g z m i) d C q)
    (hB : 0 ≤ B) (hq' : 0 ≤ q') (hu' : q' < 1) :
    Uniform r K F q₀ a f g z B q' := by
  obtain ⟨A,η,ε,τ,G,c,hA,hη,hη',hε,hτ,hG,hc',hadj,hsel,hobs⟩ :=
    uniform_preparation hr hK hB hq' hu'
  obtain ⟨b,L,hb,hp⟩ := select_with hr hsel hε hτ hc.le hq hu
  obtain ⟨ξ,hξ,hfam⟩ := hp.family hb hd hc ht
  obtain ⟨H₀,hH₀,hend⟩ := endpoint_bounds hr
  refine ⟨A,η,ξ,G,c,H₀,hA,hη,hη',hξ,hG,hc',hH₀,hend,hadj,?_⟩
  intro θ μ hθ hμ hrate
  obtain ⟨N,δ,hδ,ho⟩ := hobs θ μ hθ hμ hrate
  refine ⟨δ,hδ,?_⟩
  intro α D Z hα hD hZ 𝒱 𝒮 ℋ hf
  have h : ∀ᶠ R : ℝ in atTop, 0 < R ∧
      Ready r K F q₀ a f g z A η ξ R D B q' G c θ μ δ α H₀ Z (𝒱 R) (𝒮 R) (ℋ R) := by
    filter_upwards [hf.schedules,hfam D hD 𝒱 𝒮 ℋ hf,stage_budget hf hα K A H₀ hZ hη,
      every_wait_large hf N] with R hw ha hb' hl
    exact ⟨hw.rpos,hw,ha,hb',fun e M T => ho _ _ e M T hl⟩
  obtain ⟨R₀,hR⟩ := eventually_atTop.1 h
  exact ⟨R₀,(hR _ le_rfl).1,fun R hR' => (hR R hR').2⟩

/-- Apply the same prediction to every label, with the current
induction reserve as the required protected level. -/
theorem Ready.prediction {ι : Type*}
    (h : Ready r K F q₀ a f g z A η ξ R D B q' G c θ μ δ α H₀ Z V S H)
    {w : Label → ℝ} (hw : ∀ i, |w i - R * Ω a f g z i| ≤ D)
    (post : ℕ → Label → ℕ → Op)
    {b : Forecast.Scale ι} {P Q : Parameter → Forecast.Orbit ι} {s : Forecast.State ι}
    {N ρ V₀ ε : ℝ} {size : ι → ℝ}
    (hη : 0 < η) (he : ∀ j, e j ≤ width K)
    (hp : RoutePass r S H e U K M
      (reserve η (Weights.Phase.budget a R α V S H K A H₀ Z) M))
    (hu : RegularPath r S H e K M U B q' δ)
    (hpred : Forecast.Prediction b P Q s (minimum S H M) (width K) (minimum S H (M+1))
      q₀ N ρ V₀ ε size) (hε : ε ≤ ξ) (hv : V₀ ≤ ξ) :
    ∃ n : ℕ, Selected r S H e K M U
      (path (middle S H e M) U (physical F a f g z w R M)
        (Forecast.params b P Q s) post) η
      (reserve η (Weights.Phase.budget a R α V S H K A H₀ Z) M) n :=
  h.available hw post he ((h.loss.bounds M).2.trans (by linarith)) hp
    (h.regular e M U hu).1 hpred.paths hε hv

/-- A correction satisfying the step bounds inherits all old tests
and keeps at least twice the final margin for every new test. -/
theorem Ready.correct {T : ℕ → Label → ℕ → Op} {Y : Label → ℕ → Op} {n : ℕ}
    (h : Ready r K F q₀ a f g z A η ξ R D B q' G c θ μ δ α H₀ Z V S H)
    (hA : 1 ≤ A) (hZ : 0 ≤ Z) (hend : EndpointBounds r K H₀)
    (hs : Selected r S H e K M U T η
      (reserve η (Weights.Phase.budget a R α V S H K A H₀ Z) M) n)
    (ht : RegularPath r S H (schedule S H e M n) K (M+1) (T n) B q' δ)
    (hy : RegularPath r S H (schedule S H e M n) K (M+1) Y B q' δ)
    (hc : StepClose a R α V S H (schedule S H e M n) K M (T n) Y Z) :
    RoutePass r S H (schedule S H e M n) Y K (M+1)
      (reserve η (Weights.Phase.budget a R α V S H K A H₀ Z) (M+1)) ∧
    NewPass K r.H M (scores r S H (schedule S H e M n) Y) (2*η) ∧
    PreparedBands r S H (schedule S H e M n) K (M+1) Y G c θ μ := by
  have hall := all_trials h.clock hA hZ hend h.loss rfl h.regular hs ht
  obtain ⟨hcarry,hbands⟩ := hall.2 _ hy hc
  have hd := (h.loss.2.1.le_tsum M (fun i _ => h.loss.1 i)).trans h.loss.2.2
  exact ⟨hcarry.1,fun i j hj => le_trans (by linarith only [hd]) (hcarry.2.1 i j hj),hbands⟩

end Kirchhoff.Unified.Select
