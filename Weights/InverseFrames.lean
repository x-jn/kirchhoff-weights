module

public import Weights.InverseWeights
public import Kirchhoff.Cascade.PhysicalRows

@[expose] public section

/-!
# Physical recurrence at arbitrary node scales

In each section one pair is internal. Other slots are external and
receive the factor exp(−α d). The datum of a step occupies the receiving
row, but its bound involves the source scale.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse Cascade.Wiring
open scoped Classical

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)] {M : ℕ}

abbrev Times (m : Layout K (Fin M)) (e : Fin M) := Slice (m.left e) (m.right e)

variable (m : Layout K (Fin M)) (I : ∀ k, S k) (L R : Frames S)
    (α : ℝ) (w : Fin M → ℤ → ℝ)

def width (e : Fin M) (i : ℤ) (j : S (m.kind e)) :=
  w e i * Profile.weight α (external I (m.kind e)) i j

omit [∀ k, Fintype (S k)] in
theorem width_pos (hw : ∀ e i, 0 < w e i) (e : Fin M) (i : ℤ) (j : S (m.kind e)) :
    0 < width m I α w e i j :=
  mul_pos (hw _ _) (Profile.weight_pos _ _ _ _)

omit [∀ k, Fintype (S k)] in
@[simp] theorem width_internal (e : Fin M) (i : ℤ) :
    width m I α w e i (I (m.kind e)) = w e i := by
  simp [width, Profile.weight, Profile.exponent]

omit [∀ k, Fintype (S k)] in
theorem spatial_ratio (ha : 0 ≤ α) (e : Fin M) (i : ℤ) (j : S (m.kind e)) :
    Profile.weight α (external I (m.kind e)) i j ≤
      Real.exp α * Profile.weight α (external I (m.kind e)) (i+1) j := by
  let b := Profile.distance (i+1) - Profile.distance i
  have hb : |b| ≤ 1 := by
    unfold b
    rcases lt_trichotomy i 0 with h|rfl|h
    · rw [Profile.distance_left_step i h]
      simp
    · norm_num [Profile.distance]
    · rw [Profile.distance_right_step i h]
      simp
  let ext := external I (m.kind e)
  have hr := (Profile.factor_range ha ext hb j).2
  rw [← Profile.weight_ratio α ext (i := i) (by unfold b; ring),
    inv_mul_le_iff₀ (Profile.weight_pos _ _ _ _),mul_comm] at hr
  exact hr

def decode (x : m.States S) : m.States S :=
  fun e i => w e i.val • edgeFrame I L R α (m.kind e) i.val (x e i)

def encode (r : m.States S) : m.States S :=
  fun e i => (w e i.val)⁻¹ • (edgeFrame I L R α (m.kind e) i.val).symm (r e i)

theorem decode_encode (hw : ∀ e i, 0 < w e i) (r : m.States S) :
    decode m I L R α w (encode m I L R α w r) = r := by
  funext e i
  simp only [decode,encode,map_smul,ContinuousLinearEquiv.apply_symm_apply,
    smul_inv_smul₀ (hw e i.val).ne']

theorem encode_decode (hw : ∀ e i, 0 < w e i) (x : m.States S) :
    encode m I L R α w (decode m I L R α w x) = x := by
  funext e i
  simp only [decode,encode,map_smul,ContinuousLinearEquiv.symm_apply_apply,
    inv_smul_smul₀ (hw e i.val).ne']

theorem decode_apply (x : m.States S) (e : Fin M) (i : Times m e)
    (j : S (m.kind e)) :
    decode m I L R α w x e i j =
      width m I α w e i.val j • localFrame L R (m.kind e) i.val j (x e i j) := by
  by_cases hi : i.val ≤ 0
  · simp [decode, edgeFrame, Profile.weightedFrame, Profile.frames, width,
      localFrame, hi, block, mul_smul]
  · simp [decode, edgeFrame, Profile.weightedFrame, Profile.frames, width,
      localFrame, hi, block, mul_smul]

theorem encode_apply (r : m.States S) (e : Fin M) (i : Times m e)
    (j : S (m.kind e)) :
    encode m I L R α w r e i j =
      (width m I α w e i.val j)⁻¹ •
      (localFrame L R (m.kind e) i.val j).symm (r e i j) := by
  by_cases hi : i.val ≤ 0
  · simp [encode, edgeFrame, Profile.weightedFrame, Profile.frames, width,
      localFrame, hi, block, mul_smul]
    apply smul_comm
  · simp [encode, edgeFrame, Profile.weightedFrame, Profile.frames, width,
      localFrame, hi, block, mul_smul]
    apply smul_comm

theorem decode_first (u : m.States S) (e : Fin M) (j : S (m.kind e)) :
    decode m I L R α w u e (first _ _) j =
      width m I α w e (-(m.left e:ℤ)) j •
        L (m.kind e) j (u e (first _ _) j) := by
  rw [decode_apply, localFrame, ite_eq_left]
  · rfl
  · change -(m.left e:ℤ) ≤ 0
    omega

theorem decode_last (u : m.States S) (e : Fin M) (j : S (m.kind e)) :
    decode m I L R α w u e (last _ _) j =
      width m I α w e ((m.right e:ℤ)+1) j •
        R (m.kind e) j (u e (last _ _) j) := by
  rw [decode_apply, localFrame, ite_eq_right]
  · rfl
  · change ¬(m.right e:ℤ)+1 ≤ 0
    omega

theorem decode_continuous : Continuous (decode m I L R α w) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro i
  have hx : Continuous (fun x : m.States S => x e i) :=
    (continuous_apply i).comp (continuous_apply e)
  exact (continuous_const (y := w e i.val)).smul
    ((edgeFrame I L R α (m.kind e) i.val).continuous.comp hx)

theorem encode_continuous : Continuous (encode m I L R α w) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro i
  have hx : Continuous (fun x : m.States S => x e i) :=
    (continuous_apply i).comp (continuous_apply e)
  exact (continuous_const (y := (w e i.val)⁻¹)).smul
    ((edgeFrame I L R α (m.kind e) i.val).symm.continuous.comp hx)


def NodeBound (u : m.States S) (N : ℝ) : Prop :=
  ∀ e (i : Times m e) j, ‖u e i j‖ ≤ width m I α w e i.val j * N

def StepBound (r : m.States S) (N : ℝ) : Prop :=
  ∀ e (i : Times m e), i.val ≠ -(m.left e:ℤ) →
    ∀ j, ‖r e i j‖ ≤ width m I α w e (i.val-1) j * N

def Recurrence (A : ∀ k, ℤ → Operator (S k)) (r u : m.States S) : Prop :=
  ∀ e (i j : Times m e), j.val = i.val+1 → u e j - A (m.kind e) i.val (u e i) = r e j

def adapted (A : ∀ k, ℤ → Operator (S k)) (k : K) :=
  conjugate (A k) (edgeFrame I L R α k)

theorem recurrence_iff (hw : ∀ e i, 0 < w e i) (A : ∀ k, ℤ → Operator (S k))
    (x r : m.States S) :
    Recurrence m A r (decode m I L R α w x) ↔
      ∀ e (i j : Times m e), j.val = i.val+1 →
        x e j - scaled (adapted I L R α A (m.kind e)) (w e) i.val (x e i) =
          encode m I L R α w r e j := by
  unfold Recurrence
  apply forall_congr'
  intro e
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hij
  have hinj : Function.Injective
      (fun v => (w e j.val)⁻¹ • (edgeFrame I L R α (m.kind e) j.val).symm v) := by
    intro u v he
    have h := congrArg (fun z => w e j.val • edgeFrame I L R α (m.kind e) j.val z) he
    simpa only [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_inv_smul₀
      (hw e j.val).ne'] using h
  rw [← hinj.eq_iff]
  simp only [decode,encode,scaled_apply,adapted,conjugate_apply,map_sub,map_smul,
    ContinuousLinearEquiv.symm_apply_apply,smul_sub,inv_smul_smul₀ (hw e j.val).ne']
  rw [smul_smul, mul_comm, ← div_eq_mul_inv, hij]

variable {m I L R α w} {H G N : ℝ}

omit [∀ k, Fintype (S k)] in
theorem width_compare (I : ∀ k, S k) (α : ℝ) {L' : ℝ}
    (hw : ItineraryWeight m w L' G) (hG : 1 ≤ G) (e : Fin M)
    (i : Times m e) (j : S (m.kind e)) :
    width m I α w e i.val j ≤ G * width m I α (kept m w) e i.val j ∧
    width m I α (kept m w) e i.val j ≤ G * width m I α w e i.val j := by
  obtain ⟨h₁,h₂⟩ := hw.compare hG e i.property
  have hp := (Profile.weight_pos α (external I (m.kind e)) i.val j).le
  unfold width
  rw [← mul_assoc,← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right h₁ hp,mul_le_mul_of_nonneg_right h₂ hp⟩

theorem node_bound (I : ∀ k, S k) (α : ℝ) {L' : ℝ}
    (hw : ItineraryWeight m w L' G) (hG : 1 ≤ G) (hH : 0 ≤ H)
    (hL : FrameBound L H) (hR : FrameBound R H) (x : m.States S) :
    NodeBound m I α w (decode m I L R α (kept m w) x) (G * H * ‖x‖) := by
  intro e i j
  have hp := (width_pos m I α (kept m w) hw.kept_pos e i.val j).le
  rw [decode_apply, norm_smul, Real.norm_of_nonneg hp]
  have hx : ‖x e i j‖ ≤ ‖x‖ :=
    (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans (norm_le_pi_norm x _))
  calc
    _ ≤ (G * width m I α w e i.val j) * (H * ‖x‖) :=
      mul_le_mul (width_compare I α hw hG e i j).2
        ((hL.local_bound hR _ _ _ _).1.trans (mul_le_mul_of_nonneg_left hx hH))
        (norm_nonneg _) (hp.trans (width_compare I α hw hG e i j).2)
    _ = _ := by ring

theorem encode_bound (ha : 0 ≤ α)
    (hw : ItineraryWeight m w (Real.exp α) G)
    (hH : 0 ≤ H) (hL : FrameBound L H) (hR : FrameBound R H)
    {r : m.States S} (hN : 0 ≤ N) (hr : StepBound m I α w r N)
    (e : Fin M) (i : Times m e) (hi : i.val ≠ -(m.left e:ℤ)) :
    ‖encode m I L R α (kept m w) r e i‖ ≤ (H * (Real.exp α)^2) * N := by
  have hE := (Real.exp_pos α).le
  have ht : w e (i.val-1) ≤ Real.exp α * kept m w e i.val := by
    obtain ⟨hl,hr'⟩ := i.property
    simpa only [sub_add_cancel] using
      hw.step_bound (Real.one_le_exp_iff.mpr ha) e (i := i.val-1) (by omega) (by omega)
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ H * (Real.exp α)^2 * N)).2
  intro j
  have hp := width_pos m I α (kept m w) hw.kept_pos e i.val j
  have hsp := spatial_ratio m I α ha e (i.val-1) j
  rw [sub_add_cancel] at hsp
  have hm : width m I α w e (i.val-1) j ≤
      (Real.exp α)^2 * width m I α (kept m w) e i.val j := by
    unfold width
    refine (mul_le_mul ht hsp (Profile.weight_pos _ _ _ _).le
      (mul_nonneg hE (hw.kept_pos _ _).le)).trans_eq ?_
    ring
  rw [encode_apply, norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hp]
  refine (hL.local_bound hR _ _ _ _).2.trans ?_
  calc
    _ ≤ H * ((Real.exp α)^2 * width m I α (kept m w) e i.val j * N) :=
      mul_le_mul_of_nonneg_left ((hr e i hi j).trans
        (mul_le_mul_of_nonneg_right hm hN)) hH
    _ = _ := by ring

end Kirchhoff.Weights.Inverse
