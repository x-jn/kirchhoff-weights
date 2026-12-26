module

public import Kirchhoff.Cascade.ItineraryResidual
public import Kirchhoff.Cascade.EdgeLabels
public import Kirchhoff.Cascade.FarParameters
public import Kirchhoff.Cascade.CutProfile

@[expose] public section

/-!
# From the selected cut profiles to all Taylor comparisons

The local enumeration of the active modes is preserved throughout an edge.
The source and target charts for the middle step can omit different modes.
The full finite trajectory used below is the one whose stopping time and
passive matrices are used in the update.
-/

noncomputable section

namespace Kirchhoff.Cascade.EdgeTypes

open Set Filter BoundedContinuousFunction Modal Modal.Mark
open Trial Trial.ProfileFlight TrialArc
open Gluing (slot)
open ActiveSlots (extract)
open ReturnResidual (Parameters errorCost Realizes)

variable {N p J : ℕ} {w : ℕ → ℕ} {ξ : Type*}
  {D H m ν v r₀ R ρ C ε u τ : ℝ}
  {ω : Mode N → ℝ} {σ : ℕ → ℝ} {y : Table N w Gluing.Pair}

/-- The section of the finite problem has the same profile input as
the one used in the ideal branch. -/
theorem realizes_axis {k : K p ξ} {s : Node N w} {data : Data N w Gluing.Pair}
    (hy : y ∈ data.box) (d : Bool)
    (hs : Fintype.card (S k) = slotCount (edge s))
    (cs : Fintype.card {j : Axis k // j ≠ pair k d 0} = slotCount (edge s)) :
    Realizes (profileEquiv s (pair k d 0) (inside k d) cs) y
      (coordinates (axes k d) (extract (profileSlot s (I k) hs) (y s))) := by
  have h := ReturnResidual.realizes_coordinates (s := s) hy (axes k d) (I k) hs cs
  rwa [axes_internal] at h

section PhysicalStep

variable {k : K p ξ} {s z : Node N w} {data : Data N w Gluing.Pair}
  {d d' : Bool} {b : Branch (pair k d 0) (pair k d' 0)}
  {a : Parameters (Axis k)} {η : ↥(activeModes s) → ℝ}
  {P : Gluing.Chart (S k)}

/-- A single physical step, including a possible change of chart at the cut. -/
theorem step_comparison
    (hy : y ∈ data.box) (hst : Step s z) (hk : phase k = Fin.ofNat 4 (edge s))
    (hs : Fintype.card (S k) = slotCount (edge s))
    (ht : Fintype.card (S k) = slotCount (edge z))
    (cs : Fintype.card {j : Axis k // j ≠ pair k d 0} = slotCount (edge s))
    (ct : Fintype.card {j : Axis k // j ≠ pair k d' 0} = slotCount (edge z))
    (hds : chart s = edge s + d.toNat) (hdt : chart z = edge z + d'.toNat)
    (hη : ∀ j, a.2 j = η (profileEquiv s (pair k d 0) (inside k d) cs j))
    (hv : 0 < v) (hR : 0 ≤ R) (hR' : R ≤ ρ)
    (hc : tubeFactor a.1.1 a.1.2 H D m * ε ^ 2 ≤ v / 2)
    (htime : tubeFactor a.1.1 a.1.2 H D m * ε ^ 2 < ν * (v / 2) * R)
    (he : Estimates a.1.1 a.1.2 H m D ν (ε ^ 2) ω σ y s η)
    (hg : ∀ q, ‖q - P‖ ≤ r₀ → Cut.Guard b (a, coordinates (axes k d) q) D m v ρ)
    (hreg : ∀ q, ‖q - P‖ ≤ r₀ → Cut.RegularAt b a (coordinates (axes k d) q) C)
    (hclose : ‖extract (profileSlot s (I k) hs) (y s) - P‖ ≤ r₀)
    (hf : Flight a.1.1 a.1.2 H D m ν v R (ε ^ 2) u D ω σ y s z η
      (b.time (a, coordinates (axes k d) (extract (profileSlot s (I k) hs) (y s)))) τ) :
    Active.Comparison C (errorCost a.1.1 a.1.2 H D m ν v)
      ε (I k) (chart s = chart z) (transform (axes k d) (axes k d') b a) P
      (extract (profileSlot s (I k) hs) (y s))
      (extract (profileSlot z (I k) ht) (slot (localArc a.1.1 a.1.2 ω σ y s τ))) := by
  let e := profileEquiv s (pair k d 0) (inside k d) cs
  have hη' : η = a.2 ∘ e.symm := by
    funext j
    rw [Function.comp_apply, hη]
    exact congrArg η (e.apply_symm_apply j).symm
  rw [hη'] at he hf
  have hside := profile_equiv_same (k := k) s z hk hst.1 d d' hds hdt cs ct
  have hmark : (e (pair k d' 0)).val = markMode z :=
    (hside _).trans (congrArg Subtype.val (profileEquiv_omitted ..))
  refine ReturnResidual.comparison_of_flight hst (I k) hs ht
    (realizes_axis hy d hs cs) hmark (profile_equiv_kept s d hs cs) ?_
    (hg _ hclose) ?_ hv hR hR' hc htime he hf
  · intro j
    exact (hside _).trans (profile_equiv_kept z d' ht ct j)
  · intro q hq
    exact hreg q ((norm_sub_le_of_mem_segment hq).trans hclose)

end PhysicalStep

section CutStep

variable {k₀ : K p ξ} {s z : Node N w} {data : Data N w Gluing.Pair}
  {c : Cut (r k₀) (t k₀)}
  {a : Parameters (Axis k₀)} {η : ↥(activeModes s) → ℝ}
  {x : ℤ →ᵇ Coords (r k₀)}

/-- The three cases use the same ambient order. The flight is the
only place at which the omitted index can change. -/
theorem cut_step
    (hy : y ∈ data.box) (hst : Step s z) (hk : phase k₀ = Fin.ofNat 4 (edge s))
    (hs : Fintype.card (S k₀) = slotCount (edge s))
    (ht : Fintype.card (S k₀) = slotCount (edge z))
    (hη : ∀ d : Bool, chart s = edge s + d.toNat →
      ∀ (cs : Fintype.card {j : Axis k₀ // j ≠ pair k₀ d 0} = slotCount (edge s)) j,
        a.2 j = η (profileEquiv s (pair k₀ d 0) (inside k₀ d) cs j))
    (hv : 0 < v) (hR : 0 ≤ R) (hR' : R ≤ ρ)
    (hc : tubeFactor a.1.1 a.1.2 H D m * ε ^ 2 ≤ v / 2)
    (htime : tubeFactor a.1.1 a.1.2 H D m * ε ^ 2 < ν * (v / 2) * R)
    (he : Estimates a.1.1 a.1.2 H m D ν (ε ^ 2) ω σ y s η)
    (hframe : c.frame = CutFrame.frame (phase k₀))
    (hw : c.Windows a x D m v ρ r₀)
    (hr : c.Regular a x C r₀)
    (hclose : ‖extract (profileSlot s (I k₀) hs) (y s) - x (Wiring.time s).val‖ ≤ r₀)
    (hf : Flight a.1.1 a.1.2 H D m ν v R (ε ^ 2) u D ω σ y s z η
      (c.time (Cut.tag (Wiring.time s).val) (a, extract (profileSlot s (I k₀) hs) (y s))) τ) :
    Active.Comparison C (errorCost a.1.1 a.1.2 H D m ν v) ε (I k₀)
      (chart s = chart z) (c.F a (Wiring.time s).val) (x (Wiring.time s).val)
      (extract (profileSlot s (I k₀) hs) (y s))
      (extract (profileSlot z (I k₀) ht) (slot (localArc a.1.1 a.1.2 ω σ y s τ))) := by
  have cs (d : Bool) : Fintype.card {j : Axis k₀ // j ≠ pair k₀ d 0} = slotCount (edge s) :=
    (card_side k₀ d).trans ((card_S k₀).symm.trans hs)
  have ct (d : Bool) : Fintype.card {j : Axis k₀ // j ≠ pair k₀ d 0} = slotCount (edge z) :=
    (cs d).trans (congrArg slotCount hst.1)
  have hcoord : c.frame = (coordinates (axes k₀ true)).symm.toContinuousLinearEquiv := by
    rw [hframe]
    ext q i <;> rfl
  rcases lt_trichotomy (Wiring.time s).val 0 with hn | hn | hn
  · have hds : chart s = edge s + false.toNat := by
      rw [Wiring.chart_time, ite_eq_left hn.le]; rfl
    have hdt : chart z = edge z + false.toNat := by
      rw [Wiring.chart_time, Wiring.step_time hst, ite_eq_left (by omega)]; rfl
    rw [Cut.F_left c a hn]
    rw [Cut.tag_left hn] at hf
    exact step_comparison (b := c.left) (a := a) hy hst hk hs ht (cs false) (ct false)
      hds hdt (hη _ hds _) hv hR hR' hc htime he (hw.left _ hn) (hr.left _ hn) hclose hf
  · have hds : chart s = edge s + false.toNat := by
      rw [Wiring.chart_time, ite_eq_left hn.le]; rfl
    have hdt : chart z = edge z + true.toNat := by
      rw [Wiring.chart_time, Wiring.step_time hst, ite_eq_right (by omega)]; rfl
    rw [hn, Cut.F_central c a _ hcoord]
    rw [hn] at hclose hf
    exact step_comparison (b := c.fly) (a := a) hy hst hk hs ht (cs false) (ct true)
      hds hdt (hη _ hds _) hv hR hR' hc htime he hw.middle hr.middle hclose hf
  · have hds : chart s = edge s + true.toNat := by
      rw [Wiring.chart_time, ite_eq_right hn.not_ge]; rfl
    have hdt : chart z = edge z + true.toNat := by
      rw [Wiring.chart_time, Wiring.step_time hst, ite_eq_right (by omega)]; rfl
    rw [Cut.F_right c a _ hcoord hn]
    rw [Cut.tag_right hn] at hf
    have h₁ := hw.right _ hn
    have h₂ := hr.right _ hn
    simp only [Cut.time, Function.comp_apply, Cut.target, hcoord] at h₁ h₂ hf
    exact step_comparison (b := c.right) (a := a) hy hst hk hs ht (cs true) (ct true)
      hds hdt (hη _ hds _) hv hR hR' hc htime he h₁ h₂ hclose hf

end CutStep

section AllSteps

variable [NeZero p] {β E a f g κ L U : ℝ} {b : Factors.Values p}
  {tag : ℕ → ξ} {data : Data N w Gluing.Pair} {nominal actual : Active.Stops N w}
  {c : ∀ k : K p ξ, Cut (r k) (t k)}
  {x : ∀ k : K p ξ, ℤ →ᵇ Coords (r k)}

abbrev cutParams (β E a f g : ℝ) (b : Factors.Values p) (k : K p ξ) :
    Parameters (Axis k) := ((β,E), freq a f g b k)

theorem profile_rates (ha : 0 < a) (f g : ℝ) (b : Factors.Values p) (tag : ℕ → ξ)
    (s : Node N w) (d : Bool) (hc : chart s = edge s + d.toNat)
    (cs : Fintype.card {j : Axis (kind p tag s.1) // j ≠ pair (kind p tag s.1) d 0} =
      slotCount (edge s)) (j : Axis (kind p tag s.1)) :
    freq a f g b (kind p tag s.1) j = Far.idealRates (Factors.Ω a f g b) a s
      (profileEquiv s (pair (kind p tag s.1) d 0) (inside (kind p tag s.1) d) cs j) := by
  rw [profile_frequency ha f g b tag s d hc j, Factors.localFreq, inv_mul_eq_div]
  rfl

/-- All active comparisons at the one system of stopping times, with a
single choice of constants, including across changes of chart. -/
theorem comparisons (ha : 0 < a) (hv : 0 < v) (hR : 0 ≤ R) (hR' : R ≤ ρ)
    (hα : 0 ≤ data.α) (hδ : data.δ = δ κ J)
    (hrad : ∀ j, δ κ J j ≤ r₀)
    (hc : ∀ j, tubeFactor β E (Far.activeMax a U) D m * δ κ J j ^ 2 ≤ v / 2)
    (ht : ∀ j, tubeFactor β E (Far.activeMax a U) D m * δ κ J j ^ 2 < L / 2 * (v / 2) * R)
    (hframe : ∀ k, (c k).frame = CutFrame.frame (phase k))
    (hw : ∀ k, (c k).Windows (cutParams β E a f g b k) (x k) D m v ρ r₀)
    (hr : ∀ k, (c k).Regular (cutParams β E a f g b k) (x k) C r₀)
    (href : ∀ s, Active.reference I (kind_card p tag) data s =
      x (kind p tag s.1) (Wiring.time s).val)
    (hclock : ∀ y s z, Step s z → nominal y s =
      (c (kind p tag s.1)).time (Cut.tag (Wiring.time s).val)
        (cutParams β E a f g b _, Active.input I (kind_card p tag) y s))
    (he : Far.ArcEstimates β E a κ L U D m J (Factors.Ω a f g b) ω σ data)
    (hf : Far.Flights β E a κ L U u D m v R J (Factors.Ω a f g b) ω σ data nominal actual) :
    ∀ y ∈ data.box, Active.Comparisons I (kind_card p tag) data
      (fun k => (c k).F (cutParams β E a f g b k)) β E ω σ actual C
      (errorCost β E (Far.activeMax a U) D m (L/2) v) y := by
  intro y hy e i j hj
  let s := Wiring.node w e i
  let z := Wiring.node w e j
  have hs : Step s z := Active.step_node hj
  have hq := Active.input_error I (kind_card p tag) hy hα hδ s
  rw [href, hδ] at hq
  have hf' := hf y hy s z hs
  rw [hclock y s z hs] at hf'
  have hstep := cut_step (k₀ := kind p tag e) (a := cutParams β E a f g b (kind p tag e))
    hy hs (phase_index p tag e.val) (kind_card p tag e) (kind_card p tag e)
    (profile_rates ha f g b tag s) hv hR hR' (hc _) (ht _) (he y hy s).estimates
    (hframe _) (hw _) (hr _) (hq.trans (hrad _)) hf'
  dsimp only
  rw [hδ, href, Wiring.time_node]
  simp only [s, Wiring.time_node] at hstep
  exact hstep

end AllSteps


end Kirchhoff.Cascade.EdgeTypes
