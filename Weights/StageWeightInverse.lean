module

public import Weights.StageWeightLocal
public import Weights.InverseWeights

@[expose] public section

/-!
# Pulling the chronological weights back to the two readings of a middle

The final step of an edge can have a different generation at its target.
The two concrete profiles below give the internal weight of the a priori
bound and the one-edge weight used for the extension, respectively.
-/

noncomputable section
namespace Kirchhoff.Weights.StageWeight

open Real
open Cascade.UniformInverse (Layout)

variable {a R α : ℝ} {H : ℕ → ℝ} {L : ℕ → ℕ} {K N M : ℕ}
  {ι : Type*} {m : Layout ι (Fin N)} {v : ℕ → ℝ}

/-- Edge lengths agree with the prescribed pair of half-stays and flight. -/
def Fits (m : Layout ι (Fin N)) (L : ℕ → ℕ) : Prop :=
  ∀ e : Fin N, L e.val = m.left e + 1 + m.right e

theorem Fits.start_eq (hm : Fits m L) (e : Fin N) :
    Inverse.start m e = mark L e.val := by
  suffices ∀ n, ∀ f : Fin N, f.val = n → Inverse.start m f = mark L n from this _ e rfl
  intro n
  induction n with
  | zero =>
    intro f hf
    simp [Inverse.start, hf]
  | succ n ih =>
    intro f hf
    let b : Fin N := ⟨n, by omega⟩
    have h := Inverse.node_join (m := m) (e := b) (f := f) hf
    rw [Inverse.node_first, Inverse.node_last, ih b rfl, ← hm b] at h
    exact h.symm.trans (mark_succ L n).symm

theorem Fits.node_last_eq (hm : Fits m L) (e : Fin N) :
    Inverse.node m e ((m.right e:ℤ)+1) = mark L (e.val+1) := by
  rw [Inverse.node_last, hm.start_eq, ← hm e, mark_succ]

theorem Fits.before_final (hm : Fits m L) (e : Fin N) {i : ℤ}
    (_hi : -(m.left e:ℤ) ≤ i) (hi : i < (m.right e : ℤ)) : Inverse.node m e i + 1 < mark L (e.val+1) := by
  rw [Inverse.node, hm.start_eq, mark_succ, hm e]
  omega

theorem Fits.final (hm : Fits m L) (e : Fin N) :
    Inverse.node m e (m.right e) + 1 = mark L (e.val+1) := by
  rw [Inverse.node, hm.start_eq, mark_succ, hm e]
  omega

namespace Clock

theorem pure_admissible (h : Clock a R H L) (hα : 0 < α) (N : ℕ) :
    Admissible a α L N (fun s => varrho a R (gen L s)) := by
  refine ⟨fun _ _ => h.waits.varrho_pos _, fun s _ => ?_⟩
  obtain ⟨hc, he⟩ := h.step_factor s
  have hc' := zero_lt_one.trans_le hc
  have hr := h.waits.varrho_pos (gen L (s+1))
  have hq : varrho a R (gen L (s+1)) / varrho a R (gen L s) = (stepFactor a L s)⁻¹ := by
    rw [he]
    field_simp
  rw [hq]
  exact ⟨mul_le_of_le_one_right (inv_pos.mpr hc').le
      (exp_le_one_iff.mpr (neg_nonpos.mpr hα.le)),
    (inv_le_one_of_one_le₀ hc).trans (one_le_mul_of_one_le_of_one_le hc (one_le_exp_iff.mpr hα.le))⟩

theorem adjacent (h : Clock a R H L) (hv : ∀ s, 0 < v s)
    (hw : Admissible a α L N v) {s : ℕ} (hs : s < N) :
    v (s+1) ≤ stepFactor a L s * exp α * v s ∧
    v s ≤ stepFactor a L s * exp α * v (s+1) := by
  obtain ⟨hl,hu⟩ := hw.2 s hs
  have hc := zero_lt_one.trans_le (h.step_factor s).1
  refine ⟨(div_le_iff₀ (hv s)).mp hu, ?_⟩
  have hq : (stepFactor a L s * exp α)⁻¹ ≤ v (s+1) / v s := by
    rw [mul_inv, ← exp_neg]
    exact hl
  rw [le_div_iff₀ (hv s), inv_mul_le_iff₀ (mul_pos hc (exp_pos _))] at hq
  exact hq

theorem itinerary (h : Clock a R H L) (hm : Fits m L)
    (hv : ∀ s, 0 < v s) (hw : Admissible a α L (mark L N) v) :
    Inverse.ItineraryWeight m (fun e i => v (Inverse.node m e i))
      (exp α) (a * exp α) := by
  apply Inverse.of_chronological m v hv
  · intro e i hl hi
    have hb := hm.before_final e hl hi
    have he : stepFactor a L (Inverse.node m e i) = 1 := by
      have h0 : mark L e.val ≤ Inverse.node m e i := by
        rw [Inverse.node, hm.start_eq]
        exact Nat.le_add_right _ _
      rw [stepFactor, ite_eq_left]
      rw [gen, gen, h.edge_of_bounds h0 (by omega : Inverse.node m e i < mark L (e.val+1)),
        h.edge_of_bounds (h0.trans (Nat.le_succ _)) hb]
    have hs := h.adjacent hv hw
      ((Nat.lt_succ_self (Inverse.node m e i)).trans
        (hb.trans_le (h.strictMono.monotone e.isLt)))
    rw [he, one_mul] at hs
    exact hs
  · intro e
    have hb : Inverse.node m e (m.right e) < mark L (e.val+1) := by
      have := hm.final e
      omega
    have hs := h.adjacent hv hw (hb.trans_le (h.strictMono.monotone e.isLt))
    have hc : stepFactor a L (Inverse.node m e (m.right e)) ≤ a := by
      unfold stepFactor
      split
      · exact h.waits.growth.le
      · exact le_rfl
    have he := mul_le_mul_of_nonneg_right hc (exp_pos α).le
    exact ⟨hs.1.trans (mul_le_mul_of_nonneg_right he (hv _).le),
      hs.2.trans (mul_le_mul_of_nonneg_right he (hv _).le)⟩

/-- The a priori estimate uses the plain inverse-frequency denominator. -/
theorem pure_itinerary (h : Clock a R H L) (hm : Fits m L) (hα : 0 < α) :
    Inverse.ItineraryWeight m (fun e i => varrho a R (gen L (Inverse.node m e i)))
      (exp α) (a * exp α) :=
  h.itinerary hm (fun _ => h.waits.varrho_pos _) (h.pure_admissible hα _)

/-- The actual extension uses the localized weights at all nodes. -/
theorem extension_itinerary (h : Clock a R H L) {p : Layout ι (Fin (M+1))}
    (hm : Fits p L) (hα : 0 < α) (K : ℕ) :
    Inverse.ItineraryWeight p (fun e i => weight a R α K L M (Inverse.node p e i))
      (exp α) (a * exp α) :=
  h.itinerary hm (h.weight_pos α K M) (h.admissible hα K M)

end Clock

/-- The itinerary selected by the two different half-stay counts. -/
def chosenLayout (kind : Fin N → ι) (a R : ℝ) (H : ℕ → ℝ) (extra : ℕ → ℕ) :
    Layout ι (Fin N) :=
  ⟨kind, fun e => ⌈wait a R H e.val⌉₊ + extra e.val,
    fun e => ⌈wait a R H (e.val+1)⌉₊⟩

theorem chosenLayout_fits (kind : Fin N → ι) (a R : ℝ) (H : ℕ → ℝ) (extra : ℕ → ℕ) :
    Fits (chosenLayout kind a R H extra) (steps a R H extra) :=
  fun _ => rfl

end Kirchhoff.Weights.StageWeight

