module

public import Kirchhoff.Gevrey.StationaryOrbitData
public import Kirchhoff.Gevrey.IdealTaylorMarks

@[expose] public section

/-!
# Internal restrictions of the limiting marked derivatives

The profile hypotheses supply frames for the limiting derivatives.
The eigenvalues used below are the eigenvalues of those derivatives.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Stationary

open Cascade Cascade.Trial Cascade.UniformInverse Cascade.Directions Filter
open Cascade.EdgeTypes (kind I S kind_card)

variable {J : Type*} [Fintype J]

/-- Read the selected output coordinate after embedding a single pair
as a constant vector. For a diagonal block map all other inputs can be
chosen independently. -/
def restrict (A : Operator J) (j : J) : PairOp :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x : Pair => A (fun _ => x) j
    map_add' := by
      intro x y
      change A ((fun _ => x) + (fun _ => y)) j = _
      rw [map_add]
      rfl
    map_smul' := by
      intro a x
      change A (a • (fun _ => x)) j = _
      rw [map_smul]
      rfl }

theorem slot_formula {A : Operator J} {F : J → Pair ≃L[ℝ] Pair} {u s : J → ℝ}
    (hd : ∀ x, A (Wiring.block F x) = Wiring.block F (Profile.diagonal u s x))
    (x : Space J) (j : J) :
    A x j = F j (u j * ((F j).symm (x j)).1, s j * ((F j).symm (x j)).2) := by
  have h := hd ((Wiring.block F).symm x)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact congrFun h j

theorem restrict_apply {A : Operator J} {F : J → Pair ≃L[ℝ] Pair} {u s : J → ℝ}
    (hd : ∀ x, A (Wiring.block F x) = Wiring.block F (Profile.diagonal u s x))
    (x : Space J) (j : J) : restrict A j (x j) = A x j := by
  change A (fun _ => x j) j = A x j
  rw [slot_formula hd, slot_formula hd]

variable {B : Box} {K : ℕ} {p : Pattern B K}

def period (o : Orbit p) (s : Node o.N o.w) : PairOp :=
  restrict ((if index s ≤ o.w (edge s) then p.leftJac else p.rightJac)
    (kind p.p p.tag s.1)) (I _)

theorem period_apply (o : Orbit p) (s : Node o.N o.w)
    (x : Gluing.Chart (S (kind p.p p.tag s.1))) :
    period o s (x (I _)) =
      ((if index s ≤ o.w (edge s) then p.leftJac else p.rightJac)
        (kind p.p p.tag s.1) x) (I _) := by
  unfold period
  split
  · obtain ⟨_,_,_,hd⟩ := p.leftJac_diagonal (kind p.p p.tag s.1)
    exact restrict_apply hd x _
  · obtain ⟨_,_,_,hd⟩ := p.rightJac_diagonal (kind p.p p.tag s.1)
    exact restrict_apply hd x _

theorem inner_eq_input (o : Orbit p) (s : Node o.N o.w) :
    inner o s = Active.input I (kind_card p.p p.tag) o.x s (I _) := by
  rw [inner,Active.core_eq (I := I) (kind_card p.p p.tag) s]
  rfl

/-- Short-arc comparison on three successive nodes. The tolerance
may be chosen before the depth threshold and the scale threshold. -/
def Local (p : Pattern B K) : Prop :=
  ∀ θ : ℝ, 0 < θ → ∀ᶠ D : ℕ in atTop, ∀ᶠ o in Orbit.large p,
    ∀ s t u : Node o.N o.w, Step s t → Step t u → chart s = chart t → chart t = chart u →
      D ≤ Trial.depth s → D ≤ Trial.depth t → D ≤ Trial.depth u →
      ‖(inner o u - inner o t) - period o s (inner o t - inner o s)‖ ≤
        θ * activeCost o s t

end Kirchhoff.Gevrey.Stationary
