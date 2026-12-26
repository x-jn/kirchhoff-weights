module

public import Kirchhoff.Cascade.Wiring
public import Mathlib.Topology.Algebra.Module.Equiv.Pi

@[expose] public section

/-!
# The physical matching equations

This file converts the weighted finite inverse back to the original
coordinates. It accounts for the changes of eigenframe and the two
different scales at every generation boundary.
-/

noncomputable section

namespace Kirchhoff.Cascade.Wiring

open UniformInverse

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)]
    {N : ℕ} {w : ℕ → ℕ} {kind : Edge N → K}

/-- One stable/unstable frame per slot of each marked profile. -/
abbrev Frames (S : K → Type*) := ∀ k, S k → Plane ≃L[ℝ] Plane

def block {U : Type*} (L : U → Plane ≃L[ℝ] Plane) : Space U ≃L[ℝ] Space U :=
  ContinuousLinearEquiv.piCongrRight L

def localFrame (L R : Frames S) (k : K) (i : ℤ) (j : S k) : Plane ≃L[ℝ] Plane :=
  if i ≤ 0 then L k j else R k j

def edgeFrame (I : ∀ k, S k) (L R : Frames S) (α : ℝ)
    (k : K) (i : ℤ) : Space (S k) ≃L[ℝ] Space (S k) :=
  Profile.weightedFrame α (external I k) (block (L k)) (block (R k)) i

/-- The same frame is used at a shared internal mark, regardless of
whether the two sections have the same dimension. -/
def Shared (I : ∀ k, S k) (L R : Frames S) (kind : Edge N → K) : Prop :=
  ∀ e f : Edge N, f.val = e.val + 1 →
    R (kind e) (I (kind e)) = L (kind f) (I (kind f))

def FrameBound (L : Frames S) (H : ℝ) : Prop :=
  ∀ k j x, ‖L k j x‖ ≤ H * ‖x‖ ∧ ‖(L k j).symm x‖ ≤ H * ‖x‖


theorem finite_frame_bound [Finite K] (L R : Frames S) :
    ∃ H : ℝ, 1 ≤ H ∧ FrameBound L H ∧ FrameBound R H := by
  let size (p : Σ k, S k) := max
    (max ‖(L p.1 p.2).toContinuousLinearMap‖ ‖(L p.1 p.2).symm.toContinuousLinearMap‖)
    (max ‖(R p.1 p.2).toContinuousLinearMap‖ ‖(R p.1 p.2).symm.toContinuousLinearMap‖)
  obtain ⟨M,hM⟩ := (Set.finite_range size).bddAbove
  have hb (k : K) (j : S k) : size ⟨k,j⟩ ≤ max 1 M :=
    (hM (Set.mem_range_self _)).trans (le_max_right _ _)
  refine ⟨max 1 M,le_max_left _ _, ?_, ?_⟩
  · intro k j x
    have h := max_le_iff.mp (max_le_iff.mp (hb k j)).1
    exact ⟨((L k j).toContinuousLinearMap.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right h.1 (norm_nonneg _)),
      ((L k j).symm.toContinuousLinearMap.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right h.2 (norm_nonneg _))⟩
  · intro k j x
    have h := max_le_iff.mp (max_le_iff.mp (hb k j)).2
    exact ⟨((R k j).toContinuousLinearMap.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right h.1 (norm_nonneg _)),
      ((R k j).symm.toContinuousLinearMap.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right h.2 (norm_nonneg _))⟩

variable (I : ∀ k, S k) (L R : Frames S) (α κ : ℝ) (J : ℕ)

/-- Physical correction from the normalized unknown. -/
def decode (x : Table w kind S) : Table w kind S :=
  fun e i => unitScale κ J e • edgeFrame I L R α (kind e) i.val (x e i)

/-- Residual in the receiving norm. -/
def encode (r : Table w kind S) : Table w kind S :=
  fun e i => (unitScale κ J e)⁻¹ • (edgeFrame I L R α (kind e) i.val).symm (r e i)

def width (kind : Edge N → K) (e : Edge N) (i : ℤ) (j : S (kind e)) : ℝ :=
  unitScale κ J e * Profile.weight α (external I (kind e)) i j

omit [∀ k, Fintype (S k)] in
theorem width_pos (e : Edge N) (i : ℤ) (j : S (kind e)) :
    0 < width I α κ J kind e i j :=
  mul_pos (unit_pos _ _ _) (Profile.weight_pos _ _ _ _)


@[simp] theorem decode_apply (x : Table w kind S) (e : Edge N) (i : Times w e)
    (j : S (kind e)) :
    decode I L R α κ J x e i j =
      width I α κ J kind e i.val j • localFrame L R (kind e) i.val j (x e i j) := by
  by_cases hi : i.val ≤ 0
  · simp [decode, edgeFrame, Profile.weightedFrame, Profile.frames, width,
      localFrame, hi, block, mul_smul]
  · simp [decode, edgeFrame, Profile.weightedFrame, Profile.frames, width,
      localFrame, hi, block, mul_smul]

@[simp] theorem encode_apply (r : Table w kind S) (e : Edge N) (i : Times w e)
    (j : S (kind e)) :
    encode I L R α κ J r e i j =
      (width I α κ J kind e i.val j)⁻¹ •
      (localFrame L R (kind e) i.val j).symm (r e i j) := by
  by_cases hi : i.val ≤ 0
  · simp [encode, edgeFrame, Profile.weightedFrame, Profile.frames, width,
      localFrame, hi, block, mul_smul]
    apply smul_comm
  · simp [encode, edgeFrame, Profile.weightedFrame, Profile.frames, width,
      localFrame, hi, block, mul_smul]
    apply smul_comm

theorem decode_continuous :
    Continuous (decode (w := w) (kind := kind) I L R α κ J) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro i
  have hx : Continuous (fun x : Table w kind S => x e i) :=
    (continuous_apply i).comp (continuous_apply e)
  exact (continuous_const (y := unitScale κ J e)).smul
    ((edgeFrame I L R α (kind e) i.val).continuous.comp hx)

theorem encode_continuous :
    Continuous (encode (w := w) (kind := kind) I L R α κ J) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro i
  have hx : Continuous (fun x : Table w kind S => x e i) :=
    (continuous_apply i).comp (continuous_apply e)
  exact (continuous_const (y := (unitScale κ J e)⁻¹)).smul
    ((edgeFrame I L R α (kind e) i.val).symm.continuous.comp hx)


variable {L R} {H : ℝ}

omit [∀ k, Fintype (S k)] in
theorem FrameBound.local_bound (hL : FrameBound L H) (hR : FrameBound R H)
    (k : K) (i : ℤ) (j : S k) (v : Plane) :
    ‖localFrame L R k i j v‖ ≤ H * ‖v‖ ∧
    ‖(localFrame L R k i j).symm v‖ ≤ H * ‖v‖ := by
  unfold localFrame
  split
  · exact hL _ _ _
  · exact hR _ _ _

theorem decode_bound (hH : 0 ≤ H) (hL : FrameBound L H) (hR : FrameBound R H)
    {x : Table w kind S} (hx : H * ‖x‖ ≤ 1)
    (s : Trial.Node N w) (j : S (kind s.1)) :
    ‖sample (decode I L R α κ J x) s j‖ ≤
      unitScale κ J s.1 * Profile.weight α (external I (kind s.1)) (time s).val j := by
  have hpos := (width_pos I α κ J s.1 (time s).val j).le
  rw [sample, decode_apply, norm_smul, Real.norm_of_nonneg hpos]
  apply mul_le_of_le_one_right hpos
  refine (hL.local_bound hR _ _ _ _).1.trans (le_trans ?_ hx)
  exact mul_le_mul_of_nonneg_left
    ((norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans (norm_le_pi_norm x _))) hH


/-- The omitted first node has a boundary row and no incoming step. -/
def ResidualBound (r : Table w kind S) (ρ : ℝ) : Prop :=
  ∀ (e : Edge N) (i : Times w e), i.val ≠ -(w e.val:ℤ) →
    ∀ j : S (kind e), ‖r e i j‖ ≤ width I α κ J kind e i.val j * ρ

theorem encode_bound {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hH : 0 ≤ H) (hL : FrameBound L H) (hR : FrameBound R H)
    {r : Table w kind S} (hr : ResidualBound I α κ J r ρ)
    (e : Edge N) (i : Times w e) (hi : i.val ≠ -(w e.val:ℤ)) :
    ‖encode I L R α κ J r e i‖ ≤ H * ρ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hH hρ)).2
  intro j
  have hp := width_pos I α κ J e i.val j
  rw [encode_apply, norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hp]
  refine (hL.local_bound hR _ _ _ _).2.trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hr e i hi j) hH

/-- Solving in weighted coordinates gives exactly the physical recurrence. -/
theorem unscale {A : ∀ k, ℤ → Operator (S k)} {x r : Table w kind S}
    (h : Recurrence (fun k => conjugate (A k) (edgeFrame I L R α k))
        (encode I L R α κ J r) x) :
    Recurrence A r (decode I L R α κ J x) := by
  intro e i j hij
  have he := h e i j hij
  unfold encode at he
  unfold decode
  rw [hij] at he ⊢
  apply (edgeFrame I L R α (kind e) (i.val+1)).symm.injective
  rw [← scaled_residual _ _ (unit_pos κ J e)] at he
  simpa only [smul_inv_smul₀ (unit_pos κ J e).ne'] using
    congrArg (fun z => unitScale κ J e • z) he


omit [∀ k, Fintype (S k)] in
theorem width_internal (e : Edge N) (i : ℤ) :
    width I α κ J kind e i (I (kind e)) = unitScale κ J e := by
  simp [width,Profile.weight,Profile.exponent]

def adaptedGap (R : Frames S) (kind : Edge N → K) (g : Edge N → Plane) :
    Edge N → Plane :=
  fun e => (R (kind e) (I (kind e))).symm (g e)

def JumpBound (g : Edge N → Plane) (ρ : ℝ) : Prop :=
  ∀ e f : Edge N, f.val = e.val + 1 →
    ‖g e‖ ≤ min (unitScale κ J e) (unitScale κ J f) * ρ

omit [∀ k, Fintype (S k)] in
theorem adaptedGap_bound {ρ : ℝ} (hH : 0 ≤ H) (hR : FrameBound R H)
    {g : Edge N → Plane} (hg : JumpBound κ J g ρ)
    {e f : Edge N} (hef : f.val = e.val + 1) :
    ‖adaptedGap I R kind g e‖ / min (unitScale κ J e) (unitScale κ J f) ≤ H * ρ := by
  rw [div_le_iff₀ (lt_min (unit_pos _ _ _) (unit_pos _ _ _))]
  unfold adaptedGap
  refine (hR _ _ _).2.trans ((mul_le_mul_of_nonneg_left (hg e f hef) hH).trans ?_)
  rw [mul_comm (min _ _), mul_assoc]

/-- Separate formulas at the two ends retain the chosen common frames. -/
theorem decode_first (u : Table w kind S) (e : Edge N) (j : S (kind e)) :
    decode I L R α κ J u e (first _ _) j =
      width I α κ J kind e (-(w e.val:ℤ)) j •
        L (kind e) j (u e (first _ _) j) := by
  rw [decode_apply, localFrame, ite_eq_left]
  · rfl
  · change -(w e.val:ℤ) ≤ 0
    omega

theorem decode_last (u : Table w kind S) (e : Edge N) (j : S (kind e)) :
    decode I L R α κ J u e (last _ _) j =
      width I α κ J kind e ((w (e.val+1):ℤ)+1) j •
        R (kind e) j (u e (last _ _) j) := by
  rw [decode_apply, localFrame, ite_eq_right]
  · rfl
  · change ¬(w (e.val+1):ℤ)+1 ≤ 0
    omega

variable {I κ J}

/-- In original phase coordinates the internal disagreement is exactly
the prescribed gap. The dimensions of the two active systems play no role. -/
theorem Rows.physical_join {u : Table w kind S} {g : Edge N → Plane} {z d : Ends kind S}
    (h : Rows I κ J z (corner I κ J (adaptedGap I R kind g) d) u)
    (hc : Shared I L R kind) {e f : Edge N} (hef : f.val = e.val + 1) :
    decode I L R α κ J u e (last _ _) (I (kind e)) -
    decode I L R α κ J u f (first _ _) (I (kind f)) = g e := by
  rw [decode_last, decode_first, width_internal, width_internal, ← hc e f hef,
    ← map_smul, ← map_smul, ← map_sub, h.join hef, adaptedGap,
    ContinuousLinearEquiv.apply_symm_apply]


theorem Rows.physical_left {u : Table w kind S} {g : Edge N → Plane} {z d : Ends kind S}
    (h : Rows I κ J z (corner I κ J g d) u) {e : Edge N} (he : e.val = 0) :
    ((L (kind e) (I (kind e))).symm
      (decode I L R α κ J u e (first _ _) (I (kind e)))).2 = 0 := by
  rw [decode_first, map_smul, ContinuousLinearEquiv.symm_apply_apply, Prod.smul_snd,
    h.initial he, smul_zero]

theorem Rows.physical_right {u : Table w kind S} {g : Edge N → Plane} {z d : Ends kind S}
    (h : Rows I κ J z (corner I κ J g d) u) {e : Edge N} (he : e.val+1 = 4*N) :
    ((R (kind e) (I (kind e))).symm
      (decode I L R α κ J u e (last _ _) (I (kind e)))).1 = 0 := by
  rw [decode_last, map_smul, ContinuousLinearEquiv.symm_apply_apply, Prod.smul_fst,
    h.final he, smul_zero]

end Kirchhoff.Cascade.Wiring
