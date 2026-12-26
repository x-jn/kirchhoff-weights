module

public import Unified.FactorsMatrices
public import Unified.SelectPath

@[expose] public section

/-!
# Exact reconstruction of the new edge

After the flight, fill the free suffix with the target returns of the
same physical orbit. The complete prediction is then the chronological
array of native matrices, in the signed coordinate j−n. No test has
been recomputed and the old path is still verbatim.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Modal Modal.Mark Weights.Coupled
open Forecast (Parameter)
open scoped BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
    {b : Cut r k} {x : Cut.Base ι → ℤ →ᵇ Coords r} {l : Cut.Base ι → Coords r}
    {h : ι → ℝ} {ρ : Label → ℝ} {v : ℕ → ℕ → Parameter}
    {s n t : ℕ} {U : Label → ℕ → Op} {i : Label}

/-- Full transfer at chronological time t of a proposed edge of
outgoing length n starting at s. The value before s is unused. -/
def suffix (s : ℕ) (b : Cut r k) (x : Cut.Base ι → ℤ →ᵇ Coords r)
    (h : ι → ℝ) (ρ : Label → ℝ) (v : ℕ → ℕ → Parameter)
    (n : ℕ) (i : Label) (t : ℕ) : Op :=
  let j := t - s
  let m := (j:ℤ) - n
  let p := (v n j,h)
  cutTransfer b (Cut.tag m) ((p,x p m),ρ i)

theorem suffix_det :
    (suffix s b x h ρ v n i t).det = 1 := cutTransfer_det ..

theorem append_at :
    path s U (fun i => outCell b x l h (ρ i)) v (suffix s b x h ρ v) n i (s+t) =
      suffix s b x h ρ v n i (s+t) := by
  rw [path,ite_eq_right (by omega)]
  rcases lt_trichotomy t n with ht|rfl|ht
  · rw [ite_eq_left (by omega)]
    have he : -((s+n-(s+t+1)+1 : ℕ):ℤ) = (t:ℤ) - n := by omega
    simp only [suffix,Nat.add_sub_cancel_left,outCell,nativeMatrix,nativeArg,
      Cut.tag_left (show (t:ℤ)-n < 0 by omega),he]
  · rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl]
    simp only [suffix,Nat.add_sub_cancel_left,sub_self]
    rfl
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem append_det (hU : ∀ i t, (U i t).det = 1) :
    ∀ i t, (path s U (fun i => outCell b x l h (ρ i)) v (suffix s b x h ρ v) n i t).det = 1 := by
  intro i t
  by_cases ht : t < s
  · rw [path_before ht]
    exact hU i t
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ht)
  rw [append_at]
  exact suffix_det

/-- Equality with the actual undamped passive equation along the
selected ideal connection. -/
theorem append_clock
    (horbit : b.Orbit (v n t,h) (x (v n t,h))) :
    let p := (v n t,h)
    let j := (t:ℤ) - n
    path s U (fun i => outCell b x l h (ρ i)) v (suffix s b x h ρ v) n i (s+t) =
      PassiveTransfer.euclidean (Factors.profile p.1.1 p.2 (start (p,x p 0))) (ρ i)
        (b.clock p (x p) j) (b.clock p (x p) (j+1)) := by
  intro p j
  rw [append_at]
  simp only [suffix,Nat.add_sub_cancel_left]
  exact cutTransfer_clock horbit _ _

end Kirchhoff.Unified.Select
