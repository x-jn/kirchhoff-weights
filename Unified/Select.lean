module

public import Unified.SelectEstimates
public import Weights.PhasePolicy

@[expose] public section

/-!
# One integer for every new test

The margin, entry tolerance and count threshold precede the choice of
the stage, old orbit, forecast and proposed paths. The old scores are
unchanged until the correction of the proposed path.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.BandLimit Cascade.PassiveRoute Weights.Phase
open Forecast (Parameter Window)

variable {r : HalfStay.Route} {K : ℕ} {A C q : ℝ}

/-- Information retained after a single integer has been chosen. -/
structure Selected (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ) (K M : ℕ)
    (U : Label → ℕ → Op) (T : ℕ → Label → ℕ → Op) (η level : ℝ) (n : ℕ) : Prop where
  mem : n ∈ window S H K M
  count : Weights.Phase.outgoing S H (schedule S H e M n) M = n
  bounded : ∀ j, schedule S H e M n j ≤ width K
  before : ∀ j < M, schedule S H e M n j = e j
  middles : ∀ j ≤ M, middle S H (schedule S H e M n) j = middle S H e j
  old : ∀ i s, s < middle S H e M → T n i s = U i s
  unchanged : ∀ i a b, MarkTest K r.H i a b → b ≤ M →
    proposedScore S H e M (beforeFlight r) (incoming r) T n i a b =
      pathScore S H e (beforeFlight r) (incoming r) U i a b
  fresh : NewPass K r.H M (proposedScore S H e M (beforeFlight r) (incoming r) T n) (3*η)
  pass : Pass K r.H (M+1) (proposedScore S H e M (beforeFlight r) (incoming r) T n) level
  stable : ∀ v loss, Close K r.H (M+1)
      (proposedScore S H e M (beforeFlight r) (incoming r) T n) v loss →
    Pass K r.H (M+1) v (level-loss) ∧ NewPass K r.H M v (3*η-loss)

/-- The same angular margin protects all stages. The only clock
constraints here are the lower bound on this wait and admissibility
of the previous choices. -/
def Policy (r : HalfStay.Route) (K : ℕ) (A C q η b : ℝ) (L : ℕ) : Prop :=
  ∀ {M B : ℕ} {S H : ℕ → ℝ} {e : ℕ → ℕ} {level : ℝ}
    {U : Label → ℕ → Op} {F : Label → Cell} (post : ℕ → Label → ℕ → Op)
    {p : Parameter} {u : ℕ → Parameter} {v : ℕ → ℕ → Parameter} {R ζ g V ε : ℝ},
    (∀ j, e j ≤ width K) → level ≤ 3*η →
    RoutePass r S H e U K M level → LocalBounds r S H e K M U A →
    (∀ i, M ∈ bands K i → Controlled (F i) (r.data i (2*M)) p R C q ζ) →
    Window (minimum S H M) (width K) B p g V ε u v →
    ε ≤ R → L ≤ minimum S H M → C*(ε+ζ) ≤ b → C*V ≤ b →
    ∃ n : ℕ, Selected r S H e K M U (path (middle S H e M) U F v post) η level n

/-- Reuse precisely the separation level of the other prepared
estimates. No new choice of η is made here. -/
theorem select_with {η ξ τ : ℝ} (hr : Prepared r K)
    (hchoose : Selector r K A η ξ τ) (hξ : 0 < ξ) (hτ : 0 < τ)
    (hc : 0 ≤ C) (hq : 0 ≤ q) (hu : q < 1) :
    ∃ b : ℝ, ∃ L : ℕ, 0 < b ∧ Policy r K A C q η b L := by
  obtain ⟨L,b,hb,hh⟩ := outgoing hr hc hq hu hξ hτ
  refine ⟨b,L,hb,?_⟩
  intro M B S H e level U F post p u v R ζ g V ε hadm hl hp hloc hf hw he hL hd hv
  let T := path (middle S H e M) U F v post
  have hpre : ∀ n ∈ window S H K M, ∀ i s, s < middle S H e M → T n i s = U i s :=
    fun _ _ _ _ hs => path_before hs
  obtain ⟨n,hn,hbound,hfresh,hpass⟩ :=
    hchoose S H e M U T level hadm hl hp hloc hpre (hh hf hw he hL hd hv)
  have hbefore : ∀ j < M, schedule S H e M n j = e j := propose_before e M _ n
  exact ⟨n,hn,scheduled_count e hn,hbound,hbefore,fun _ hj => middle_agree hbefore hj,
    hpre n hn,old_scores hpre n hn,hfresh,hpass,
    fun _ _ h => ⟨Pass.perturb hpass h,hfresh.perturb h⟩⟩

theorem select (hr : Prepared r K) (hA : 1 ≤ A)
    (hc : 0 ≤ C) (hq : 0 ≤ q) (hu : q < 1) :
    ∃ η b : ℝ, ∃ L : ℕ, 0 < η ∧ η < 1 ∧ 0 < b ∧
      Adjacent r K η ∧ Policy r K A C q η b L := by
  obtain ⟨η,ξ,τ,hη,hη',hξ,hτ,hgap,hchoose⟩ := uniform_selector hr hA
  obtain ⟨b,L,hb,h⟩ := select_with hr hchoose hξ hτ hc hq hu
  exact ⟨η,b,L,hη,hη',hb,hgap,h⟩

end Kirchhoff.Unified.Select
