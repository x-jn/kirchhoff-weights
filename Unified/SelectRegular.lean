module

public import Unified.SelectDirection
public import Unified.SelectPlace
public import Weights.PhaseAgree

@[expose] public section

/-!
# Preservation of the one-step bounds on an appended prediction

Both new samples are controlled by one forecast on the full candidate.
The total variation on an incoming sample only uses its own subinterval.
The stored tolerance on the old segment can be any number in the
permitted induction range.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Weights.Phase Finset
open Forecast (Parameter Window)

theorem variation_offset (u : ℕ → Parameter) (k j : ℕ) :
    Forecast.variation (fun t => u (k+t)) j ≤ Forecast.variation u (k+j) := by
  rw [Forecast.variation,Forecast.variation,sum_range_add]
  simp only [← add_assoc k]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => norm_nonneg _)

variable {r : HalfStay.Route} {K M n : ℕ} {S H : ℕ → ℝ} {e : ℕ → ℕ}
    {U : Label → ℕ → Op} {post : ℕ → Label → ℕ → Op} {F G : Label → Cell}
    {p : Parameter} {u : ℕ → Parameter} {v : ℕ → ℕ → Parameter}
    {d C q ζ η level δ V ε g : ℝ}

theorem Selected.regular
    (h : Selected r S H e K M U (path (middle S H e M) U F v post) η level n)
    (hold : RegularPath r S H e K M U C q δ)
    (hC : 0 ≤ C) (he : ε ≤ d) (hδ : 0 ≤ δ) (hsmall : C * (ε+ζ) ≤ δ)
    (ht : C * V ≤ δ)
    (hf : ∀ i, M ∈ bands K i →
      Controlled (F i) (r.data i (2*M)) p d C q ζ ∧
      CellBounds (G i) (r.data i (2*M+1)) p d C q ζ)
    (hw : Window (minimum S H M) (width K) (minimum S H (M+1)) p g V ε u v)
    (hd : ∀ i t, (path (middle S H e M) U F v post n i t).det = 1)
    (hp : ∀ i j, post n i (middle S H e M+n+1+j) = (G i).arc j (v n (n+1+j))) :
    RegularPath r S H (schedule S H e M n) K (M+1)
      (path (middle S H e M) U F v post n) C q δ := by
  refine regular_append h.mem (hold.agree (fun j hj => (h.before j hj).symm)
    (fun i t ht => (h.old i t ht).symm) hd) ?_ ?_
  · intro i hi
    have ho : (r.data i (2*M)).out := by
      change (2*M)%2 = 0
      omega
    have hb := CellBounds.outgoing (hf i hi).1 ho
    refine hb.regular_exact (u := v n) hC he (hd i)
      (fun j hj => hw.near n h.mem j (by omega))
      ((mul_le_mul_of_nonneg_left (hw.total n h.mem (n-1) (by omega)) hC).trans ht)
      hsmall hδ ?_ ?_
    · intro k hk
      rw [timeAt,ite_eq_left ho,path,ite_eq_right (by omega),ite_eq_left (by omega),
        show middle S H e M + n - (middle S H e M + (n-(k+1)) + 1) = k by omega,
        Nat.add_sub_cancel_left]
    intro _
    rw [path,ite_eq_right (by omega),ite_eq_right (lt_irrefl _),ite_eq_left rfl]
  intro i hi
  have ho : ¬(r.data i (2*M+1)).out := by
    change ¬ (2*M+1)%2 = 0
    omega
  have hv := (variation_offset (v n) (n+1) (minimum S H (M+1)-1)).trans
    (hw.total n h.mem _ (by omega))
  refine (hf i hi).2.regular_exact (u := fun k => v n (n+1+k)) hC he (hd i)
    (fun j hj => hw.near n h.mem _ (by omega))
    ((mul_le_mul_of_nonneg_left hv hC).trans ht) hsmall hδ ?_
    (fun h₁ => (ho h₁).elim)
  intro j _
  rw [timeAt,ite_eq_right ho,path_after (by omega)]
  exact hp i j

end Kirchhoff.Unified.Select
