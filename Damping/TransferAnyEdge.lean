module

public import Damping.TransferTame

@[expose] public section

/-!
# A tame edge with any two marks

No relation is required between the two periods, their means or their
durations. Only the motion of each period on its own half is charged.
The waiting lengths may be arbitrary. The next state's other reading
is included in the variation of the parameter.
-/

noncomputable section
namespace Damping.Transfer

open Kirchhoff Kirchhoff.Cascade.Products
open Kirchhoff.Weights.Old (Readings Reference Period Controlled Layout clip)
open Kirchhoff.Weights.Old.Period
open Finset Real

variable {Q : Type*} [PseudoMetricSpace Q] {X : Readings Q} {P : Reference Q}
variable {L : Layout} {v : ℕ → ℝ} {C M B r ρ k κ : ℝ} {s t f n : ℕ}

/-- The neighborhood bounds of one fixed marked family. -/
structure Mark (P : Q → Period) (C M : ℝ) : Prop where
  valid : ∀ q, Valid M (P q)
  smooth : ∀ q q', Close (P q) (P q') (C^2*dist q q')

theorem Mark.motion {A : Q → Period} (hA : Mark A C M)
    (h : X.Local P L v C M r n) (hv : ∀ u, 0 < v u) {u : ℕ} (hu : u < n) :
    Close (A (X.source (u+1))) (A (X.source u)) ((X.data P C v).e u) := by
  have he := (X.step_le u).trans (le_add_of_nonneg_left
    (add_nonneg (h.nonneg u hu) (hv u).le))
  have hd : C^2 ≤ 2*C^2 := by linarith only [sq_nonneg C]
  exact (hA.smooth _ _).mono (mul_le_mul hd he dist_nonneg (by positivity))

theorem edge_bound {A D : Q → Period} (h : X.Local P L v C M r n) (hv : ∀ u, 0 < v u)
    (hC : 1 ≤ C) (hcm : C ≤ M) (hM : Real.exp 1 ≤ M) (hA : Mark A C M) (hD : Mark D C M)
    (hr : 0 ≤ r) (hr' : r < 1) (hρ : 0 < ρ) (hs : ρ ≤ slowThreshold M)
    (hk : k^2 ≤ (2*M)⁻¹)
    (htame : ∑ u ∈ range n, X.weight v u ≤ κ) (hκ : 2*C^2*κ ≤ 1)
    (hst : s ≤ t) (htn : t ≤ n)
    (hl : ∀ u, s ≤ u → u < t → u < f →
      Close (X.guide u) (A (X.source u)) (C*r^(f-u)))
    (hh : ∀ u, s ≤ u → u < t → f < u →
      Close (X.guide u) (D (X.source u)) (C*r^(u-1-f))) (B : ℝ) :
    Controlled (oldConst M r B) (segment (fun u => reduced k (X.arc u) ρ) s (t-s)) := by
  have he := ((X.data P C v).sub_drift
    (fun _ hu => h.error_nonneg hv hu) hst htn).trans (Readings.error_sum htame P hκ)
  have hm := (Real.exp_pos _).trans_le hM
  refine Controlled.mono ?_ (oldConst_edge M r B)
  refine single_reduced (f := f) (P := fun u => A (X.source u)) (Q := fun u => D (X.source u))
    hM (slow_of_threshold hm hρ hs) hk hr hr' hst
    (fun _ _ hu => h.actual _ (hu.trans_le htn)) (fun _ _ _ => hA.valid _)
    (fun _ _ _ => hD.valid _) (fun _ _ hu => h.error_nonneg hv (hu.trans_le htn)) he
    ?_ ?_ (fun _ _ hu _ => hA.motion h hv (hu.trans_le htn))
    (fun _ _ hu _ => hD.motion h hv (hu.trans_le htn))
  · intro u hu ht hf
    refine ((h.track_bound hv hC (ht.trans_le htn)).trans (hl u hu ht hf)).mono ?_
    rw [add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right hcm (pow_nonneg hr _)) le_rfl
  · intro u hu ht hf
    refine ((h.track_bound hv hC (ht.trans_le htn)).trans (hh u hu ht hf)).mono ?_
    rw [add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right hcm (pow_nonneg hr _)) le_rfl

end Damping.Transfer
