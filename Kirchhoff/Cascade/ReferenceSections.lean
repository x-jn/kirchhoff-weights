module

public import Kirchhoff.Cascade.ReferenceTable
public import Kirchhoff.Cascade.CutProfile
public import Kirchhoff.Cascade.CutWindows
public import Kirchhoff.Cascade.TrialTaylor

@[expose] public section

/-!
# Continued cuts supply the finite reference equations

Only the visit with signed time zero uses the central branch. The
variational operator in each row is the derivative of the actual
branch sampled at that visit. The same compact visit estimates apply
to all truncations, including both copies of each marked end.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.Reference

open Gluing ActiveSlots ProfileFlight UniformInverse Filter BoundedContinuousFunction
open Kirchhoff.Modal
open scoped Topology

variable {N : ℕ} {w : ℕ → ℕ} {K : Type*} {kind : Wiring.Edge N → K}
    {δ R : ℕ → ℝ} {α C : ℝ} {ρ : ℕ → Label → ℝ} {marked : ℕ → Pair}
    {μ B : ℝ}

section Along

variable {S : K → Type*} [∀ k, Fintype (S k)] (I : ∀ k, S k)
    (hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val)
    {l u : ∀ k, Chart (S k)} {z : ∀ k, ℤ → Chart (S k)}

/-- Sampling and extracting recover the exact signed-time coordinates. -/
theorem reference_eq (s : Node N w) :
    Active.reference I hc (data I hc z marked w δ α R C ρ) s =
      z (kind s.1) (Wiring.time s).val :=
  extract_sample I hc z s


theorem reference_node (e : Wiring.Edge N) (j : Wiring.Times w e) :
    Active.reference I hc (data I hc z marked w δ α R C ρ) (Wiring.node w e j) =
      z (kind e) j.val := by
  rw [reference_eq, Wiring.time_node]
  rfl

theorem along {F : Active.Maps S} {A : Active.Derivatives S}
    (h : ∀ k i, DifferentiableAt ℝ (F k i) (z k i) ∧
      F k i (z k i) = z k (i+1) ∧ A k i = fderiv ℝ (F k i) (z k i)) :
    Active.Along I hc (data I hc z marked w δ α R C ρ) F A := by
  intro e i j hij
  dsimp only
  rw [reference_node, reference_node, hij]
  exact h _ _

theorem tails (hl : Supported I l) (hu : Supported I u) (hz : Converges z l u μ B) :
    Active.TailDecay I hc (data I hc z marked w δ α R C ρ) μ B := by
  intro s j hj
  rw [reference_eq]
  exact external_bound hl hu hz s j hj

end Along

section Profiles

variable {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    {r t : ∀ k, ι k} {b : ∀ k, Cut (r k) (t k)} {p : ∀ k, Cut.Base (ι k)}
    {x : ∀ k, ℤ →ᵇ Mark.Coords (r k)} {l u : ∀ k, Mark.Coords (r k)}
    (I : ∀ k, Axis (r k))
    (hc : ∀ e, Fintype.card (Axis (r (kind e))) = slotCount e.val)


theorem cut_along (hx : ∀ k, (b k).Orbit (p k) (x k)) :
    Active.Along I hc (data I hc (fun k i => x k i) marked w δ α R C ρ)
      (fun k => (b k).F (p k)) (fun k => (b k).A (p k) (x k)) :=
  along I hc (fun k i => (hx k).along i)

theorem cut_converges {ν A : ℝ} (hμ : μ ≤ ν) (hA : A ≤ B)
    (hx : ∀ k, Cut.Geometric ν A (x k) (l k) (u k)) :
    Converges (fun k i => x k i) l u μ B := by
  intro k i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le)
  split
  · next hi => exact (hx k).left_profile_bound hμ hi
  · next hi => exact (hx k).right_profile_bound hμ (lt_of_not_ge hi)

theorem cut_tails {ν A : ℝ} (hμ : μ ≤ ν) (hA : A ≤ B)
    (hl : Supported I l) (hu : Supported I u)
    (hx : ∀ k, Cut.Geometric ν A (x k) (l k) (u k)) :
    Active.TailDecay I hc (data I hc (fun k i => x k i) marked w δ α R C ρ) μ B :=
  tails I hc hl hu (cut_converges hμ hA hx)


theorem cut_decay {ν A : ℝ} (hμ : μ ≤ ν) (hA : A ≤ B)
    (hj : Joined I l u kind) (hl : Supported I l) (hu : Supported I u)
    (hx : ∀ k, Cut.Geometric ν A (x k) (l k) (u k)) :
    Residual.ReferenceDecay
      (data I hc (fun k i => x k i) (shared I l u kind) w δ α R C ρ) μ B :=
  decay hc hj hl hu (cut_converges hμ hA hx)

variable {β E D m v a ε : ℝ} {ν : ∀ k, ι k → ℝ}
    (d : ∀ k, Axis (r k) ≃ Axis (t k))
    (hf : ∀ k, (b k).frame = (coordinates (d k)).symm.toContinuousLinearEquiv)

theorem initial_margin (s : Node N w) :
    Mark.margin β E 0 0 (activeMark s) (fun i => sample I hc (fun k n => x k n) s i.val) =
      Mark.rad β E (r (kind s.1)) (x (kind s.1) (Wiring.time s).val) :=
  margin_eq I hc (fun k n => x k n) s _ (Equiv.refl _) β E

include hf in
theorem final_margin (s : Node N w) :
    Mark.margin β E 0 0 (activeMark s) (fun i => sample I hc (fun k n => x k n) s i.val) =
      Mark.rad β E (t (kind s.1))
        ((b (kind s.1)).frame.symm (x (kind s.1) (Wiring.time s).val)) := by
  rw [margin_eq I hc _ s _ (d (kind s.1)) β E, hf]
  rfl


include hf in
theorem cut_margin (hε : 0 ≤ ε)
    (hw : ∀ k, (b k).Windows ((β,E),ν k) (x k) D m v a ε) (s : Node N w) :
    (2*m)^2 ≤ Mark.margin β E 0 0 (activeMark s)
      (fun i => sample I hc (fun k n => x k n) s i.val) := by
  let j := kind s.1
  let n := (Wiring.time s).val
  have hq : ‖x j n - x j n‖ ≤ ε := by simpa using hε
  rcases lt_trichotomy n 0 with hn | hn | hn
  · rw [initial_margin]
    exact ((hw j).left n hn _ hq).safe.margin
  · rw [initial_margin]
    change (2*m)^2 ≤ Mark.rad β E (r j) (x j n)
    rw [hn] at hq ⊢
    exact ((hw j).middle _ hq).safe.margin
  · rw [final_margin I hc d hf]
    exact ((hw j).right n hn _ hq).safe.margin

include hf in
theorem table_margin (hε : 0 ≤ ε)
    (hw : ∀ k, (b k).Windows ((β,E),ν k) (x k) D m v a ε) (s : Node N w) :
    2*m^2 ≤ Mark.margin β E 0 0 (activeMark s)
      (fun i => (data I hc (fun k n => x k n) marked w δ α R C ρ).ref s i.val) :=
  le_trans (by nlinarith [sq_nonneg m]) (cut_margin I hc d hf hε hw s)

end Profiles

end Kirchhoff.Cascade.Trial.Reference
