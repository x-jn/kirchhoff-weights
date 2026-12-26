module

public import Weights.OldCutBox
public import Weights.OldCutFlight

@[expose] public section

/-!
# Lipschitz bounds at a moving reading

These estimates compare the very same return at two nearby readings.
Their constants are independent of the integer on the bilateral cut.
In particular, a single narrower interval can select the stopping
point for all trials of a fixed step.
-/

noncomputable section
namespace Kirchhoff.Weights.Old

open Cascade Cascade.MarkTemplates Filter Metric Set
open CutReference

theorem duration_cut {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι} (b : Cut r k)
    (j : Fin 3) (w : Modal.Mark.Params r) : (cutPeriod b j w).duration = b.time j w := by
  fin_cases j <;> rfl

variable {a f g β E δ D : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}
    {P : CutAssembly.System a f g β E y T} {X : Four m P}

def BranchReadings (X : Four m P) (d : Fin 4) (δ J : ℝ) : Prop :=
  ∀ p ∈ inputs a f g β E d δ, ∀ p' ∈ inputs a f g β E d δ, ∀ i : ℤ,
    Period.Close (visitPeriod X d p i) (visitPeriod X d p' i) (J * dist p p')

theorem branch_readings (h : Room X δ D) (d : Fin 4) :
    ∀ᶠ J : ℝ in atTop, BranchReadings X d δ J := by
  let S := inputs a f g β E d δ
  have hS := compact_inputs a f g β E d δ
  have hx (p) (hp : p ∈ S) := ((X d).smooth p (inputs_inside h d hp)).1.continuousAt
  have hc (p) (hp : p ∈ S) := (X d).continued p (inputs_inside h d hp)
  have hz (j : Fin 3) := compact_cut
    (compact_on hS (fun _ hp => (hx _ hp).continuousWithinAt) j)
    (inside_on hS hx (fun p hp => (hc p hp).inside) j)
  obtain ⟨L,hL,hz'⟩ := ((eventually_ge_atTop (0:ℝ)).and (eventually_all.mpr hz)).exists
  let K := max 1 (X d).C
  filter_upwards [eventually_ge_atTop (L*K)] with J hJ p hp q hq i

  have hi : dist (p,(X d).x p i) (q,(X d).x q i) ≤ K * dist p q := by
    rw [Prod.dist_eq]
    refine max_le (le_mul_of_one_le_left dist_nonneg (le_max_left _ _)) ?_
    have hh := (X d).control.ordinary p (inputs_inside h d hp) q (inputs_inside h d hq)
    rw [dist_eq_norm,dist_eq_norm]
    refine (show ‖(X d).x p i - (X d).x q i‖ ≤ ‖(X d).x p - (X d).x q‖ from
      ((X d).x p - (X d).x q).norm_coe_le_norm i).trans (hh.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hv := hz' (Cut.tag i) _ (visit_mem hp rfl) _ (visit_mem hq rfl)
  refine hv.mono ((mul_le_mul_of_nonneg_left hi hL).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hJ dist_nonneg

theorem all_branch_readings (h : Room X δ D) :
    ∀ᶠ J : ℝ in atTop, ∀ d, BranchReadings X d δ J :=
  eventually_all.mpr (branch_readings h)

end Kirchhoff.Weights.Old

