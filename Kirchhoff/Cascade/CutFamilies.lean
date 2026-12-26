module

public import Kirchhoff.Cascade.EdgeFamilies
public import Kirchhoff.Cascade.ActiveSections
public import Kirchhoff.Cascade.CutDecay
public import Kirchhoff.Cascade.CutMarks
public import Kirchhoff.Cascade.CutReturns

@[expose] public section

/-!
# Continued cut orbits as physical edge families

The native frequency variables are the two or three modes of the
active union. Both marked limits are prescribed in the corresponding
charts. Reading the initial state on the central source section and
summing the actual return times gives the family used in the passive
exclusions, with no selector depending on a spectator frequency.
-/

noncomputable section

namespace Kirchhoff.Cascade

open Set Function Filter Modal Modal.Mark Factors MarkTemplates BoundedContinuousFunction
open scoped Topology

namespace MarkTemplates

/-- The canonical placement of the active union in the ordered triple.
No state or tangent variable for an absent mode is used in the section. -/
def placement : (r : Fin 4) → Fin (modes r) ↪ Fin 3
  | 0 => .refl _
  | 1 => Fin.castSuccEmb
  | 2 => .refl _
  | 3 => Fin.castSuccEmb

theorem placement_inclusion (r : Fin 4) (d : Bool) (i : Fin 2) :
    placement r (inclusion d r i) = embedPair d r i := by
  cases d <;> fin_cases r <;> fin_cases i <;> rfl

theorem placement_active (e : EdgeData) :
    activeFreq (placement e.1) e = active e := by
  obtain ⟨r, x, y⟩ := e
  fin_cases r
  · rfl
  · funext i; fin_cases i <;> rfl
  · rfl
  · funext i; fin_cases i <;> rfl

end MarkTemplates

namespace Cut

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {a f g β E μ C K : ℝ} {r : Fin 4} {pair : Bool → Fin 2 ↪ ι}
    {y : Key → Pair} {T : Key → ℝ} {v : Bool → Fin 2 → ℝ}
    {b : Cut (pair false 0) (pair true 0)} {h : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- Pullback and reconstruction preserve both endpoints on the actual
frequency template. -/
theorem edge_active (j : ι ↪ Fin 3)
    (hpair : ∀ d i, j (pair d i) = embedPair d r i)
    {e : EdgeData} (he : e ∈ range (Profile.template a f g r)) :
    edge r pair (activeFreq j e) = e := by
  obtain ⟨x, rfl⟩ := he
  have hω (d : Bool) (i : Fin 2) :
      activeFreq j (Profile.template a f g r x) (pair d i) =
        endpoint d (Profile.template a f g r x) i := by
    rw [activeFreq, comp_apply, hpair]
    exact triple_template a f g d r x i
  exact Prod.ext rfl (Prod.ext (Prod.ext (hω false 0) (hω false 1))
    (Prod.ext (hω true 0) (hω true 1)))

variable {o k : ι}

/-- Physical state at time zero, where the central flight starts. -/
def initial (β E : ℝ) (h : ι → ℝ) (x : ℤ →ᵇ Coords o) : State ι :=
  start (params β E h, x 0)

theorem continuousOn_initial {W : Set (ι → ℝ)} {x : (ι → ℝ) → ℤ →ᵇ Coords o}
    {B : Cut o k} (hx : ContinuousOn x W) (ho : ∀ h ∈ W, B.Orbit (params β E h) (x h)) :
    ContinuousOn (fun h => initial β E h (x h)) W := by
  have hp : Continuous (params (ι := ι) β E) := continuous_const.prodMk continuous_id
  have he : ContinuousOn (fun h => x h 0) W :=
    (continuous_eval_const (0 : ℤ)).comp_continuousOn hx
  intro h hh
  exact (contDiffAt_start (B.fly.valid (ho h hh).central_mem.1)).continuousAt.comp_continuousWithinAt_of_eq
    ((hp.continuousOn.prodMk he) h hh) rfl

/-- No change of active spaces occurs here. The same central initial
state supplies both tails, and both signs refer to the actual section
coordinates of the corresponding full period. -/
theorem Continued.activeTails
    {x : ℤ →ᵇ Coords (pair false 0)} {l u : Coords (pair false 0)}
    (hc : b.Continued μ C K (params β E h) x l u)
    (hμ : 0 < μ) (hv : ∀ d i, v d i ^ 2 = 1)
    (hl : start (params β E h, l) = markedState a r pair y v false h)
    (hu : start (b.target (params β E h, u)) = markedState a r pair y v true h)
    (hL : b.time 0 (params β E h, l) = markedTime a r pair T false h)
    (hR : b.time 2 (params β E h, u) = markedTime a r pair T true h) :
    ActiveTails a β y T pair v (edge r pair h) h (initial β E h x)
      (b.leftTimes (params β E h) x) (b.rightTimes (params β E h) x) := by
  have hp := hc.toOrbit.past_returns hc.first hμ hc.geometric.past
  have hf := hc.toOrbit.future_returns hc.last hμ hc.geometric.future
  rw [hl, hL] at hp
  rw [hu, hR] at hf
  exact ⟨hv, hp, hf, hc.toOrbit.oriented.1, hc.toOrbit.oriented.2⟩

/-- A continuation on one open active-frequency neighborhood gives the
physical family for the corresponding phase. No regularity of the choice
of crossing times is needed in this conversion. -/
theorem edgeFamily (j : ι ↪ Fin 3) (hpair : ∀ d i, j (pair d i) = embedPair d r i)
    (hμ : 0 < μ) (hv : ∀ d i, v d i ^ 2 = 1)
    {W : Set (ι → ℝ)} (hW : W ∈ 𝓝 (activeFreq j (Profile.nominal a f g r)))
    {x : (ι → ℝ) → ℤ →ᵇ Coords (pair false 0)}
    {l u : (ι → ℝ) → Coords (pair false 0)}
    (hx : ContinuousOn x W)
    (hc : ∀ h ∈ W, b.Continued μ C K (params β E h) (x h) (l h) (u h))
    (hm : ∀ h ∈ W,
      start (params β E h, l h) = markedState a r pair y v false h ∧
      start (b.target (params β E h, u h)) = markedState a r pair y v true h ∧
      b.time 0 (params β E h, l h) = markedTime a r pair T false h ∧
      b.time 2 (params β E h, u h) = markedTime a r pair T true h) :
    EdgeFamily a f g β y T r := by
  refine EdgeFamily.of_active j pair hpair hW (fun h => initial β E h (x h))
    (fun h => b.leftTimes (params β E h) (x h))
    (fun h => b.rightTimes (params β E h) (x h))
    (continuousOn_initial hx (fun h hh => (hc h hh).toOrbit)) ?_
  intro e he hw
  obtain ⟨hl, hu, ht, ht'⟩ := hm _ hw
  have hr := (hc _ hw).activeTails hμ hv hl hu ht ht'
  rw [edge_active j hpair he] at hr
  exact ⟨v, hr⟩

end Cut

end Kirchhoff.Cascade
