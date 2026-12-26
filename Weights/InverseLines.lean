module

public import Weights.InverseFrames

@[expose] public section

/-!
# Projection rows from the actual endpoint lines

The forms act in the physical pair coordinates. The right-hand form
annihilates a line near the stable eigenspace. The left-hand form
annihilates a line near the unstable eigenspace.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse
open Cascade.Wiring (Frames FrameBound)

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)] {M : ℕ}

abbrev Forms (m : Layout K (Fin M)) (S : K → Type*) :=
  ∀ e : Fin M, S (m.kind e) → (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ)

variable (m : Layout K (Fin M)) (I : ∀ k, S k) (L R : Frames S)
    (α : ℝ) (w : Fin M → ℤ → ℝ)

/-- A common margin for all scalar rows, including the two ends.
Unused forms at internal joins may be the exact end forms. -/
def ProjectionGap (p : Forms m S) (η : ℝ) : Prop :=
  ∀ e j,
    η ≤ |(p e j).1 (R (m.kind e) j (1,0))| ∧
    |(p e j).1 (R (m.kind e) j (0,1))| ≤ |(p e j).1 (R (m.kind e) j (1,0))| ∧
    η ≤ |(p e j).2 (L (m.kind e) j (0,1))| ∧
    |(p e j).2 (L (m.kind e) j (1,0))| ≤ |(p e j).2 (L (m.kind e) j (0,1))|

def slopes (p : Forms m S) : m.Ends S := fun e j =>
  (-(p e j).1 (R (m.kind e) j (0,1)) / (p e j).1 (R (m.kind e) j (1,0)),
   -(p e j).2 (L (m.kind e) j (1,0)) / (p e j).2 (L (m.kind e) j (0,1)))

def targets (p : Forms m S) (d : m.Ends S) : m.Ends S := fun e j =>
  ((d e j).1 / (width m I α w e ((m.right e:ℤ)+1) j * (p e j).1 (R (m.kind e) j (1,0))),
   (d e j).2 / (width m I α w e (-(m.left e:ℤ)) j * (p e j).2 (L (m.kind e) j (0,1))))

def EndBound (d : m.Ends S) (N : ℝ) : Prop :=
  ∀ e j, |(d e j).1| ≤ width m I α w e ((m.right e:ℤ)+1) j * N ∧
    |(d e j).2| ≤ width m I α w e (-(m.left e:ℤ)) j * N

/-- On each line choose a vector within κ of the corresponding frame
vector. The norm condition is automatic for Euclidean unit covectors,
since the pair norm used in Lean is the maximum norm. -/
def LinesClose (p : Forms m S) (κ : ℝ) : Prop :=
  ∀ e j,
    (1 ≤ ‖(p e j).1‖ ∧ ∃ v, (p e j).1 v = 0 ∧ ‖v - R (m.kind e) j (0,1)‖ ≤ κ) ∧
    (1 ≤ ‖(p e j).2‖ ∧ ∃ v, (p e j).2 v = 0 ∧ ‖v - L (m.kind e) j (1,0)‖ ≤ κ)

theorem form_apply (P : Plane →L[ℝ] ℝ) (E : Plane ≃L[ℝ] Plane) (a : ℝ) (v : Plane) :
    P (a • E v) = a * (P (E (1,0)) * v.1 + P (E (0,1)) * v.2) := by
  have hv : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by
    ext <;> simp
  conv => lhs; rw [hv]
  simp only [map_smul, map_add, smul_eq_mul]
  ring

variable {m I L R α w} {H G N η : ℝ} {p : Forms m S}

theorem pair_op_norm (E : Plane ≃L[ℝ] Plane) (P : Plane →L[ℝ] ℝ)
    (hH : 0 < H) (hE : ∀ x, ‖E.symm x‖ ≤ H * ‖x‖) :
    ‖P‖ ≤ (|P (E (1,0))| + |P (E (0,1))|) * H := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have he := form_apply P E 1 (E.symm x)
  rw [one_smul, E.apply_symm_apply, one_mul] at he
  rw [Real.norm_eq_abs,he,mul_assoc,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hx₁ : |(E.symm x).1| ≤ ‖E.symm x‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le (E.symm x)
  have hx₂ : |(E.symm x).2| ≤ ‖E.symm x‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le (E.symm x)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hx₁.trans (hE x)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hx₂.trans (hE x)) (abs_nonneg _))

private theorem gap_of_small {a b : ℝ} {P : Plane →L[ℝ] ℝ}
    (hH : 0 < H) (hp : 1 ≤ ‖P‖) (h : ‖P‖ ≤ (a+b)*H)
    (hb : b ≤ ‖P‖ * (1 / (2*H))) : 1/(2*H) ≤ a ∧ b ≤ a := by
  have h₂ : 0 < 2 * H := by positivity
  rw [← mul_div_assoc, mul_one, le_div_iff₀ h₂] at hb
  constructor
  · rw [div_le_iff₀ h₂]
    nlinarith
  · apply le_of_mul_le_mul_right _ hH
    nlinarith

private theorem small_of_kernel (P : Plane →L[ℝ] ℝ) (z : Plane)
    (hv : ∃ v, P v = 0 ∧ ‖v-z‖ ≤ 1/(2*H)) :
    |P z| ≤ ‖P‖ * (1/(2*H)) := by
  obtain ⟨v,hv,he⟩ := hv
  have h := (P.le_opNorm (v-z)).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  simpa only [map_sub,hv,zero_sub,norm_neg,Real.norm_eq_abs] using h

omit [∀ k, Fintype (S k)] in
theorem LinesClose.gap (hp : LinesClose m L R p (1/(2*H))) (hH : 0 < H)
    (hL : FrameBound L H) (hR : FrameBound R H) :
    ProjectionGap m L R p (1/(2*H)) := by
  intro e j
  obtain ⟨⟨hr,hr'⟩,⟨hl,hl'⟩⟩ := hp e j
  have ur := pair_op_norm (R (m.kind e) j) (p e j).1 hH (fun x => (hR _ _ x).2)
  have ul := pair_op_norm (L (m.kind e) j) (p e j).2 hH (fun x => (hL _ _ x).2)
  rw [add_comm] at ul
  obtain ⟨h₁,h₂⟩ := gap_of_small hH hr ur (small_of_kernel _ _ hr')
  exact ⟨h₁,h₂,gap_of_small hH hl ul (small_of_kernel _ _ hl')⟩


omit [∀ k, Fintype (S k)] in
theorem ProjectionGap.nonzero (h : ProjectionGap m L R p η) (hη : 0 < η)
    (e : Fin M) (j : S (m.kind e)) :
    (p e j).1 (R (m.kind e) j (1,0)) ≠ 0 ∧ (p e j).2 (L (m.kind e) j (0,1)) ≠ 0 := by
  obtain ⟨hr,_,hl,_⟩ := h e j
  exact ⟨abs_pos.mp (hη.trans_le hr), abs_pos.mp (hη.trans_le hl)⟩

omit [∀ k, Fintype (S k)] in
theorem ProjectionGap.slopes_bound (h : ProjectionGap m L R p η) (hη : 0 < η)
    (e : Fin M) (j : S (m.kind e)) : ‖slopes m L R p e j‖ ≤ 1 := by
  obtain ⟨hr,hr',hl,hl'⟩ := h e j
  simp only [slopes,Prod.norm_def,Real.norm_eq_abs,abs_div,abs_neg]
  exact max_le ((div_le_one (hη.trans_le hr)).2 hr') ((div_le_one (hη.trans_le hl)).2 hl')

private theorem line_target_bound {a b y c : ℝ} (hc : 0 ≤ c) (ha : 0 < a)
    (hη : 0 < η) (hb : η ≤ |b|) (hy : |y| ≤ a * c) :
    |y / (a*b)| ≤ c / η := by
  rw [abs_div, abs_mul, abs_of_pos ha,div_le_div_iff₀ (mul_pos ha (hη.trans_le hb)) hη]
  calc
    _ ≤ a * c * |b| := mul_le_mul hy hb hη.le (mul_nonneg ha.le hc)
    _ = _ := by ring

omit [∀ k, Fintype (S k)] in
theorem ProjectionGap.targets_bound (h : ProjectionGap m L R p η) (hη : 0 < η)
    {L' : ℝ} (hw : ItineraryWeight m w L' G) (hG : 1 ≤ G) (hN : 0 ≤ N)
    {d : m.Ends S} (hd : EndBound m I α w d N)
    (e : Fin M) (j : S (m.kind e)) :
    ‖targets m I L R α (kept m w) p d e j‖ ≤ G * N / η := by
  obtain ⟨hr,_,hl,_⟩ := h e j
  have hp := mul_nonneg (zero_le_one.trans hG) hN
  have hb (i : Times m e) :
      width m I α w e i.val j * N ≤ width m I α (kept m w) e i.val j * (G * N) := by
    exact (mul_le_mul_of_nonneg_right (width_compare I α hw hG e i j).1 hN).trans_eq
      (by ring)
  rw [targets,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le
    (line_target_bound hp (width_pos m I α _ hw.kept_pos e _ j) hη hr
      ((hd e j).1.trans (hb (last _ _))))
    (line_target_bound hp (width_pos m I α _ hw.kept_pos e _ j) hη hl
      ((hd e j).2.trans (hb (first _ _))))

section Continuity

variable {W : Type*} [TopologicalSpace W] {P : W → Forms m S} {D : W → m.Ends S}

omit [∀ k, Fintype (S k)] in
theorem slopes_continuous (hP : Continuous P) (hη : 0 < η)
    (hg : ∀ t, ProjectionGap m L R (P t) η) :
    Continuous (fun t => slopes m L R (P t)) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro j
  have hp : Continuous (fun t => P t e j) :=
    (continuous_apply j).comp ((continuous_apply e).comp hP)
  unfold slopes
  exact ((hp.fst.clm_apply continuous_const).neg.div
      (hp.fst.clm_apply continuous_const) (fun t => ((hg t).nonzero hη e j).1)).prodMk
    ((hp.snd.clm_apply continuous_const).neg.div
      (hp.snd.clm_apply continuous_const) (fun t => ((hg t).nonzero hη e j).2))

omit [∀ k, Fintype (S k)] in
theorem targets_continuous (I : ∀ k, S k) (α : ℝ) (hw : ∀ e i, 0 < w e i)
    (hP : Continuous P) (hD : Continuous D) (hη : 0 < η)
    (hg : ∀ t, ProjectionGap m L R (P t) η) :
    Continuous (fun t => targets m I L R α w (P t) (D t)) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro j
  have hp : Continuous (fun t => P t e j) :=
    (continuous_apply j).comp ((continuous_apply e).comp hP)
  have hd : Continuous (fun t => D t e j) :=
    (continuous_apply j).comp ((continuous_apply e).comp hD)
  unfold targets
  exact (hd.fst.div (continuous_const.mul (hp.fst.clm_apply continuous_const))
      (fun t => mul_ne_zero (width_pos m I α _ hw _ _ _).ne'
        ((hg t).nonzero hη e j).1)).prodMk
    (hd.snd.div (continuous_const.mul (hp.snd.clm_apply continuous_const))
      (fun t => mul_ne_zero (width_pos m I α _ hw _ _ _).ne'
        ((hg t).nonzero hη e j).2))

end Continuity

theorem ProjectionGap.right_iff (h : ProjectionGap m L R p η) (hη : 0 < η)
    (I : ∀ k, S k) (α : ℝ) (hw : ∀ e i, 0 < w e i) (x : m.States S) (d : m.Ends S)
    (e : Fin M) (j : S (m.kind e)) :
    (p e j).1 (decode m I L R α w x e (last _ _) j) = (d e j).1 ↔
    (x e (last _ _) j).1 - (slopes m L R p e j).1 * (x e (last _ _) j).2 =
      (targets m I L R α w p d e j).1 := by
  rw [decode_last,form_apply,add_comm (_ * _) (_ * _)]
  exact line_row (width_pos _ _ _ _ hw _ _ _) (h.nonzero hη e j).1 _ _ _

theorem ProjectionGap.left_iff (h : ProjectionGap m L R p η) (hη : 0 < η)
    (I : ∀ k, S k) (α : ℝ) (hw : ∀ e i, 0 < w e i) (x : m.States S) (d : m.Ends S)
    (e : Fin M) (j : S (m.kind e)) :
    (p e j).2 (decode m I L R α w x e (first _ _) j) = (d e j).2 ↔
    (x e (first _ _) j).2 - (slopes m L R p e j).2 * (x e (first _ _) j).1 =
      (targets m I L R α w p d e j).2 := by
  rw [decode_first,form_apply]
  exact line_row (width_pos _ _ _ _ hw _ _ _) (h.nonzero hη e j).2 _ _ _

end Kirchhoff.Weights.Inverse
