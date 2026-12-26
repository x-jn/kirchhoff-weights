module

public import Kirchhoff.Gevrey.ActiveInversePattern

@[expose] public section

/-!
# The comparison estimate in physical trial coordinates

For the comparison the unknown is the difference of the actual inputs,
including the reference points. Testing at the two ends uses the common
frame at the first end and the full phase pair at the artificial end.
-/

noncomputable section

namespace Kirchhoff.Gevrey.ActiveInverse

open Cascade Cascade.Trial Cascade.Trial.Active Cascade.MarkedFrames
open Cascade.Gluing (Pair)
open scoped Classical

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)]
    {N : ℕ} {w : ℕ → ℕ} {kind : Wiring.Edge N → K}
    (I : ∀ k, S k) (hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val)
    {L R : Wiring.Frames S} {A : Derivatives S} {x y : Table N w Pair}
    {Φ Ψ : Boundary N w} {b H : ℝ}

def physical (x : Table N w Pair) : Wiring.Table w kind S :=
  fun e i => input I hc x (Wiring.node w e i)

theorem physical_apply (x : Table N w Pair) (e : Wiring.Edge N)
    (i : Wiring.Times w e) (j : S (kind e)) :
    physical I hc x e i j = x (Wiring.node w e i) (modeAt I hc (Wiring.node w e i) j) := rfl

theorem physical_core (x : Table N w Pair) (e : Wiring.Edge N) (i : Wiring.Times w e) :
    physical I hc x e i (I (kind e)) = x (Wiring.node w e i) (core (Wiring.node w e i)) := by
  rw [physical_apply,core_eq (I := I) hc]
  rfl

theorem physical_sample (x : Table N w Pair) (s : Node N w) :
    Wiring.sample (physical I hc x) s = input I hc x s := by
  obtain ⟨e,k⟩ := s
  let d := UniformInverse.sliceEquiv (w e.val) (w (e.val+1))
  change input I hc x ⟨e,d (d.symm k)⟩ = input I hc x ⟨e,k⟩
  let f : Fin (length w e.val + 1) → Gluing.Chart (S (kind e)) :=
    fun i => input I hc x (⟨e,i⟩ : Node N w)
  exact congrArg f (d.apply_symm_apply k)

/-- Exact comparison between the active supremum and the norm used
in the finite inverse. Omitted entries are not counted here. -/
theorem physical_norm (hb : 0 ≤ b) :
    ‖physical I hc x‖ ≤ b ↔ ∀ s, ∀ i : Mode N, i.val ∈ activeAt (edge s) →
      i.val ≠ omitted s → ‖x s i‖ ≤ b := by
  constructor
  · intro h s i hi hn
    obtain ⟨j,rfl⟩ := modeAt_covers I hc hi hn
    change ‖input I hc x s j‖ ≤ b
    rw [← physical_sample,Wiring.sample]
    exact (norm_le_pi_norm _ _).trans
      ((norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans h))
  · intro h
    exact (pi_norm_le_iff_of_nonneg hb).2 fun e =>
      (pi_norm_le_iff_of_nonneg hb).2 fun i =>
        (pi_norm_le_iff_of_nonneg hb).2 fun j =>
          h _ _ (modeAt_active I hc (Wiring.node w e i) j) (profileSlot_ne_omitted _ _ _)

/-- A pointwise defect estimate at a changing projected line. -/
theorem line_difference {φ ψ : Pair →L[ℝ] ℝ} {u v : Pair}
    (hu : φ u = 0) (hv : ψ v = 0) (h : ‖φ - ψ‖ * ‖v‖ ≤ b) : |φ (u-v)| ≤ b := by
  rw [map_sub,hu,zero_sub,abs_neg,← Real.norm_eq_abs]
  have he : (φ - ψ) v = φ v := by
    change φ v - ψ v = φ v
    rw [hv,sub_zero]
  exact ((congrArg norm he).symm.le.trans ((φ - ψ).le_opNorm v)).trans h

/-- At an endpoint one may either pay the cost of the changed form or
bound the two small inputs directly. -/
theorem SelectedOf.line_difference (hx : SelectedOf Φ x) (hy : SelectedOf Ψ y)
    (hnorm : ∀ s i v, ‖Φ s i v‖ ≤ ‖v‖)
    (hl : ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
      i.val ∉ supportAt (chart s) →
      ‖Φ s i - Ψ s i‖ * ‖y s i‖ ≤ b ∨ ‖x s i‖ + ‖y s i‖ ≤ b) :
    ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
      i.val ∉ supportAt (chart s) → |Φ s i ((x-y) s i)| ≤ b := by
  intro s hs i hi he
  rcases hl s hs i hi he with hk | hk
  · exact ActiveInverse.line_difference (hx s hs i hi he) (hy s hs i hi he) hk
  · rw [← Real.norm_eq_abs]
    exact (hnorm s i _).trans ((norm_sub_le _ _).trans hk)


/-- The proof only uses the actual maps in individual retained
coordinates, with no extension to the remaining passive variables. -/
def StepDefect (A : Derivatives S) (x : Table N w Pair) (b : ℝ) : Prop :=
  ∀ (e : Wiring.Edge N) (i j : Wiring.Times w e), j.val = i.val + 1 →
    ‖physical I hc x e j - A (kind e) i.val (physical I hc x e i)‖ ≤ b

theorem physical_defects (hr : StepDefect I hc A x b)
    (hj : ∀ s t, Join s t → ‖x s (core s) - x t (core t)‖ ≤ b)
    (hl : ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
      i.val ∉ supportAt (chart s) → |Φ s i (x s i)| ≤ b)
    (h₀ : ∀ e : Wiring.Edge N, e.val = 0 →
      |((L (kind e) (I (kind e))).symm (x (left w e) (core (left w e)))).2| ≤ b)
    (hT : ∀ e : Wiring.Edge N, e.val+1 = 4*N →
      |((R (kind e) (I (kind e))).symm (x (right w e) (core (right w e)))).1| ≤ b) :
    Defects I L R A (rowsOf I hc Φ) (physical I hc x) b := by
  refine ⟨hr,?_,?_,?_,?_⟩
  · intro e f hef
    rw [physical_core,physical_core]
    exact hj _ _ (side_join hef)
  · intro e j hj
    simp only [physical_apply,rowsOf]
    have aux (s : Node N w) (hs : Endpoint s) (j : S (kind s.1)) (hj : j ≠ I (kind s.1)) :
        |Φ s (modeAt I hc s j) (x s (modeAt I hc s j))| ≤ b :=
      hl s hs _ (modeAt_active I hc s j) (profileSlot_external _ _ hj)
    exact ⟨aux (right w e) (right_endpoint w e) j hj,aux (left w e) (left_endpoint w e) j hj⟩
  · intro e he
    rw [physical_core]
    exact h₀ e he
  · intro e he
    rw [physical_core]
    exact hT e he


section PatternEstimate

open Cascade.EdgeTypes

variable {B : Box} {a n : ℕ} {p : Pattern B a} {η C : ℝ}

/-- Domain for the comparison step. The trial table is usually a
difference of the two restrictions to one common shorter clock. -/
def PhysicalEstimate (p : Pattern B a) (η : ℝ) (n : ℕ) (C : ℝ) : Prop :=
  ∀ (N : ℕ) (w : ℕ → ℕ), (∀ m, n ≤ w m) → ∀ (Φ : Boundary N w) (x : Table N w Pair)
    (b : ℝ), Close p.route Φ η → 0 ≤ b →
    (∀ s t, Join s t → x s = x t) →
    (∀ s, ∀ i : Mode N, i.val = omitted s → x s i = 0) →
    StepDefect EdgeTypes.I (kind_card p.p p.tag) p.jac x b →
    (∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
      i.val ∉ supportAt (chart s) → |Φ s i (x s i)| ≤ b) →
    (∀ e : Wiring.Edge N, e.val = 0 →
      ((frames p.P (EdgeTypes.kind p.p p.tag e) (EdgeTypes.I _)).symm
        (x (left w e) (core (left w e)))).2 = 0) →
    (∀ e : Wiring.Edge N, e.val + 1 = 4*N → ‖x (right w e) (core (right w e))‖ ≤ b) →
    ∀ s, ∀ i : Mode N, i.val ∈ activeAt (edge s) → ‖x s i‖ ≤ C*b

theorem Estimate.physical (h : Estimate p η n C) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ PhysicalEstimate p η n D := by
  obtain ⟨H,hH,_,hR⟩ := Wiring.finite_frame_bound (frames p.P) (frames p.Q)
  have hH' := zero_lt_one.trans_le hH
  refine ⟨C*H,mul_pos hC hH',?_⟩
  intro N w hw Φ x b hΦ hb hj ho hr hl h₀ hT
  have hc := kind_card (N := N) p.p p.tag
  have hbb := le_mul_of_one_le_left hb hH
  have hb' := hb.trans hbb
  have hd : Defects EdgeTypes.I (frames p.P) (frames p.Q) p.jac
      (rowsOf EdgeTypes.I hc Φ) (ActiveInverse.physical EdgeTypes.I hc x) (H*b) := by
    refine physical_defects EdgeTypes.I hc (fun e i j hij => (hr e i j hij).trans hbb) ?_
      (fun s hs i hi he => (hl s hs i hi he).trans hbb) ?_ ?_
    · intro s t hst
      rw [hj s t hst,core_join hst,sub_self,norm_zero]
      exact hb'
    · intro e he
      rw [h₀ e he,abs_zero]
      exact hb'
    · intro e he
      have hp := (hR (EdgeTypes.kind p.p p.tag e) (EdgeTypes.I _)
        (x (right w e) (core (right w e)))).2.trans
          (mul_le_mul_of_nonneg_left (hT e he) hH'.le)
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hp
      exact (max_le_iff.mp hp).1
  have hn := h N w hw Φ _ _ hΦ hb' hd
  rw [← mul_assoc] at hn
  have hd' := mul_nonneg (mul_pos hC hH').le hb
  intro s i hi
  by_cases he : i.val = omitted s
  · rw [ho s i he,norm_zero]
    exact hd'
  · exact (physical_norm EdgeTypes.I hc hd').mp hn s i hi he

end PatternEstimate

#print axioms Estimate.physical
#print axioms SelectedOf.line_difference

end Kirchhoff.Gevrey.ActiveInverse
