module

public import Weights.PhaseAdvance
public import Weights.PhaseDrift

@[expose] public section

/-!
# Propagating the one-step approximation and the scalar margins together

A selected model extends the existing path at the current tolerance.
The common stepwise comparison gives both the regularity of every
corrected trial and the losses in all scalar tests.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Unified.Stage Filter
open Unified.Select (Selected)

variable {r : HalfStay.Route} {K M n : ℕ} {S H V D : ℕ → ℝ} {e : ℕ → ℕ}
    {a R α B q δ A η C c θ μ Y J : ℝ}
    {T U : Label → ℕ → Op} {P : ℕ → Label → ℕ → Op}

theorem Budgeted.mono (h : Budgeted δ D) (hle : δ ≤ η) :
    Budgeted η D := ⟨h.1,h.2.1,h.2.2.trans hle⟩

theorem double_budget {𝒱 𝒮 ℋ : ℝ → ℕ → ℝ} (h : Family a 𝒱 𝒮 ℋ)
    (hα : 0 < α) (K : ℕ) (A Y : ℝ) (hJ : 0 ≤ J) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop,
      let D := budget a R α (𝒱 R) (𝒮 R) (ℋ R) K A Y J
      Budgeted η D ∧ Budgeted (δ/4) D := by
  filter_upwards [stage_budget h hα K A Y hJ (lt_min hη (by positivity : 0 < δ/4))]
    with R hb
  exact ⟨hb.mono (min_le_left ..),hb.mono (min_le_right ..)⟩

theorem RegularPath.initial (hd : ∀ i j, (T i j).det = 1) :
    RegularPath r S H e K 0 T B q δ := by
  refine ⟨hd,?_⟩
  intro i j hj
  exact (Nat.not_lt_zero _ (mem_retained.mp hj).2).elim

/-- The estimates available before solving the nonlinear correction.
A whole family of trial paths may be inserted in the universal clause. -/
def Protected (r : HalfStay.Route) (a R α : ℝ) (V S H : ℕ → ℝ) (e : ℕ → ℕ)
    (K M n : ℕ) (T P : Label → ℕ → Op) (η : ℝ) (D : ℕ → ℝ)
    (B q δ A C c θ μ J : ℝ) : Prop :=
  let f := schedule S H e M n
  LocalBounds r S H f K (M+1) P A ∧ PreparedBands r S H f K (M+1) P C c θ μ ∧
  ∀ U : Label → ℕ → Op, (∀ i j, (U i j).det = 1) → StepClose a R α V S H f K M P U J →
    RegularPath r S H f K (M+1) U B q (allowance δ D (M+1)) ∧
    LocalBounds r S H f K (M+1) U A ∧
    Carries r S H e f K M T U η D ∧ PreparedBands r S H f K (M+1) U C c θ μ

theorem protect_trials (hw : Schedule a R V S H)
    (hA : 1 ≤ A) (hJ : 0 ≤ J) (hend : EndpointBounds r K Y)
    (hD : Budgeted η D) (hδ : Budgeted (δ/2) D) (hd : D = budget a R α V S H K A Y J)
    (hall : UniformBands r S H K B q δ A η C c θ μ)
    (hs : Selected r S H e K M T P η (reserve η D M) n)
    (hmodel : RegularPath r S H (schedule S H e M n) K (M+1) (P n) B q
      (allowance δ D M)) :
    Protected r a R α V S H e K M n T (P n) η D B q δ A C c θ μ J := by
  have hp := hmodel.mono (hδ.allowance_bounds M).2
  have ht := all_trials hw hA hJ hend hD hd hall hs hp
  refine ⟨(hall _ _ _ hp).1,ht.1,?_⟩
  intro U hU hx
  have hu := hx.allow hw hs.bounded hA hJ hd hmodel hU
  have hu' := hu.mono (hδ.allowance_bounds _).2
  exact ⟨hu,(hall _ _ _ hu').1,ht.2 _ hu' hx⟩

variable {X : ℕ → Type*} (ok : ∀ M, (ℕ → ℕ) → X M → Prop)
    (link : ∀ M, (ℕ → ℕ) → X M → ℕ → X (M+1) → Prop)
    (transfer : ∀ M, X M → Label → ℕ → Op)

def withReturns (r : HalfStay.Route) (S H : ℕ → ℝ) (K : ℕ)
    (B q δ : ℝ) (D : ℕ → ℝ) (M : ℕ) (e : ℕ → ℕ) (x : X M) : Prop :=
  ok M e x ∧ RegularPath r S H e K M (transfer M x) B q (allowance δ D M)

theorem advance_protected {x : X M} (hw : Schedule a R V S H)
    (hA : 1 ≤ A) (hJ : 0 ≤ J) (hend : EndpointBounds r K Y)
    (hD : Budgeted η D) (hδ : Budgeted (δ/2) D) (hd : D = budget a R α V S H K A Y J)
    (hall : UniformBands r S H K B q δ A η C c θ μ)
    (hs : Selected r S H e K M (transfer M x) P η (reserve η D M) n)
    (hmodel : RegularPath r S H (schedule S H e M n) K (M+1) (P n) B q
      (allowance δ D M))
    (solve : Protected r a R α V S H e K M n (transfer M x) (P n) η D B q δ A C c θ μ J →
      ∃ y : X (M+1), ok (M+1) (schedule S H e M n) y ∧ link M e x n y ∧
        (∀ i j, (transfer (M+1) y i j).det = 1) ∧
        StepClose a R α V S H (schedule S H e M n) K M (P n) (transfer (M+1) y) J) :
    Advance (withReturns ok transfer r S H K B q δ D) link transfer r S H K η D M e x := by
  have ht := protect_trials hw hA hJ hend hD hδ hd hall hs hmodel
  obtain ⟨y,hy,hl,hu,hc⟩ := solve ht
  obtain ⟨hr,_,hcarry,_⟩ := ht.2.2 _ hu hc
  exact ⟨n,y,hs.mem,⟨hy,hr⟩,hl,hcarry⟩

end Kirchhoff.Weights.Phase
