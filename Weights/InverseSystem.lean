module

public import Weights.InverseRows
public import Weights.InverseLines

@[expose] public section

/-!
# The physical linear equations

A shared internal pair is represented twice so that a jump can be
prescribed. The sign of g is the value on the preceding edge minus
the value on the following edge. The left and right forms are stored
in the order right, left to match the unstable, stable corner rows.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse
open Cascade.Wiring (Frames FrameBound)

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)] {M : ℕ}
    (m : Layout K (Fin M)) (I : ∀ k, S k) (L R : Frames S)
    (α : ℝ) (w : Fin M → ℤ → ℝ)

def SharedFrames : Prop :=
  ∀ e f : Fin M, f.val = e.val+1 → R (m.kind e) (I (m.kind e)) = L (m.kind f) (I (m.kind f))

def JumpBound (g : Fin M → Plane) (N : ℝ) : Prop :=
  ∀ e f : Fin M, f.val = e.val+1 → ‖g e‖ ≤ w e ((m.right e:ℤ)+1) * N

def gap (g : Fin M → Plane) (e : Fin M) :=
  (R (m.kind e) (I (m.kind e))).symm (g e)

def EndConditions (p : Forms m S) (g : Fin M → Plane) (d : m.Ends S)
    (u : m.States S) : Prop :=
  (∀ e f : Fin M, f.val = e.val+1 →
    u e (last _ _) (I (m.kind e)) - u f (first _ _) (I (m.kind f)) = g e) ∧
  (∀ e j, ¬linkR m I e j → (p e j).1 (u e (last _ _) j) = (d e j).1) ∧
  (∀ e j, ¬linkL m I e j → (p e j).2 (u e (first _ _) j) = (d e j).2)

/-- All forcing, jump and projected boundary equations, without
coordinate transformations or estimates in their definition. -/
def Equations (A : ∀ k, ℤ → Operator (S k)) (p : Forms m S) (g : Fin M → Plane)
    (d : m.Ends S) (r u : m.States S) : Prop :=
  Recurrence m A r u ∧ EndConditions m I p g d u

def rhs (p : Forms m S) (g : Fin M → Plane) (d : m.Ends S) (r : m.States S) :
    m.States S :=
  pack m (encode m I L R α w r)
    (corner m I w (gap m I R g) (targets m I L R α w p d))

def system (A : ∀ k, ℤ → Operator (S k)) (p : Forms m S) :
    m.States S →ₗ[ℝ] m.States S :=
  network m (adapted I L R α A) w (boundary m I w (slopes m L R p))

variable {m I L R α w} {G H N η : ℝ} {p : Forms m S}

omit [∀ k, Fintype (S k)] in
theorem gap_bound (I : ∀ k, S k) {L' : ℝ} (hw : ItineraryWeight m w L' G) (hG : 1 ≤ G)
    (hH : 0 ≤ H) (hR : FrameBound R H)
    {g : Fin M → Plane} (hN : 0 ≤ N) (hg : JumpBound m w g N)
    (e f : Fin M) (hf : f.val = e.val+1) :
    |(gap m I R g e).1 / rightScale m (kept m w) e| ≤ H * G * N ∧
    |-(gap m I R g e).2 / leftScale m (kept m w) f| ≤ H * G * N := by
  have ha : 0 < rightScale m (kept m w) e := hw.kept_pos _ _
  have hb : 0 < leftScale m (kept m w) f := hw.kept_pos _ _
  have hh : w e ((m.right e:ℤ)+1) ≤
      G * min (rightScale m (kept m w) e) (leftScale m (kept m w) f) := by
    rw [mul_min_of_nonneg _ _ (zero_le_one.trans hG),le_min_iff]
    constructor
    · exact (hw.compare hG e (last _ _).property).1
    · rw [hw.shared e f hf,leftScale,kept_first]
      exact le_mul_of_one_le_left (hw.pos f _ (first _ _).property).le hG
  have h : ‖gap m I R g e‖ /
      min (rightScale m (kept m w) e) (leftScale m (kept m w) f) ≤ H * G * N := by
    rw [div_le_iff₀ (lt_min ha hb)]
    apply (hR _ _ _).2.trans
    exact (mul_le_mul_of_nonneg_left ((hg e f hf).trans
      (mul_le_mul_of_nonneg_right hh hN)) hH).trans_eq (by ring)
  exact ⟨(join_data ha hb _).1.trans h,(join_data ha hb _).2.trans h⟩

theorem joined_iff (hw : ∀ e i, 0 < w e i) (hs : SharedFrames m I L R)
    (α : ℝ) (z : m.Ends S) (g : Fin M → Plane) (d : m.Ends S) (x : m.States S)
    {e f : Fin M} (hf : f.val = e.val+1) :
    RowR m I w z (gap m I R g) d x e (I (m.kind e)) ∧
    RowL m I w z (gap m I R g) d x f (I (m.kind f)) ↔
    decode m I L R α w x e (last _ _) (I (m.kind e)) -
    decode m I L R α w x f (first _ _) (I (m.kind f)) = g e := by
  rw [rows_join _ _ _ _ _ _ _ hw hf,decode_last,decode_first,width_internal,width_internal,
    ← hs e f hf,← map_smul,← map_smul,← map_sub]
  unfold leftScale rightScale gap
  constructor
  · intro h
    rw [h,ContinuousLinearEquiv.apply_symm_apply]
  · intro h
    rw [← h,ContinuousLinearEquiv.symm_apply_apply]


theorem rows_iff_conditions (hw : ∀ e i, 0 < w e i) (hs : SharedFrames m I L R)
    (α : ℝ) (hp : ProjectionGap m L R p η) (hη : 0 < η)
    (g : Fin M → Plane) (d : m.Ends S) (x : m.States S) :
    Rows m I w (slopes m L R p) (gap m I R g) (targets m I L R α w p d) x ↔
    EndConditions m I p g d (decode m I L R α w x) := by
  let z := slopes m L R p
  let d' := targets m I L R α w p d
  rw [rows_iff]
  constructor
  · intro h
    refine ⟨fun e f he => ?_,fun e j hj => ?_,fun e j hj => ?_⟩
    · exact (joined_iff hw hs α z g d' x he).mp ⟨(h e _).1,(h f _).2⟩
    · exact (hp.right_iff hη I α hw x d e j).mpr
        ((rowR_line m I w z (gap m I R g) d' x hj).mp (h e j).1)
    · exact (hp.left_iff hη I α hw x d e j).mpr
        ((rowL_line m I w z (gap m I R g) d' x hj).mp (h e j).2)
  · rintro ⟨h₀,h₁,h₂⟩ e j
    constructor
    · by_cases hj : linkR m I e j
      · obtain ⟨rfl,hj'⟩ := hj
        have hf : (nextEdge e).val = e.val+1 := by simp only [nextEdge]; omega
        exact ((joined_iff hw hs α z g d' x hf).mpr (h₀ _ _ hf)).1
      · exact (rowR_line m I w z (gap m I R g) d' x hj).mpr
          ((hp.right_iff hη I α hw x d e j).mp (h₁ e j hj))
    · by_cases hj : linkL m I e j
      · obtain ⟨rfl,hj'⟩ := hj
        have hf : e.val = (prevEdge e).val+1 := by simp only [prevEdge]; omega
        exact ((joined_iff hw hs α z g d' x hf).mpr (h₀ _ _ hf)).2
      · exact (rowL_line m I w z (gap m I R g) d' x hj).mpr
          ((hp.left_iff hη I α hw x d e j).mp (h₂ e j hj))

theorem system_iff (hw : ∀ e i, 0 < w e i) (hs : SharedFrames m I L R)
    (α : ℝ) (hp : ProjectionGap m L R p η) (hη : 0 < η)
    (A : ∀ k, ℤ → Operator (S k)) (g : Fin M → Plane)
    (d : m.Ends S) (x r : m.States S) :
    system m I L R α w A p x = rhs m I L R α w p g d r ↔
      Equations m I A p g d r (decode m I L R α w x) := by
  rw [system,rhs,network_iff,rows_iff_conditions hw hs α hp hη,
    Equations,recurrence_iff _ _ _ _ _ _ hw]
  exact and_comm

def rhsConstant (H G α η : ℝ) : ℝ :=
  max (H * (Real.exp α)^2) (max (H * G) (G / η))

theorem rhsConstant_pos (H : ℝ) (hG : 0 < G) (α : ℝ) (hη : 0 < η) :
    0 < rhsConstant H G α η :=
  lt_of_lt_of_le (div_pos hG hη)
    ((le_max_right _ _).trans (le_max_right _ _))

theorem rhs_bound (ha : 0 ≤ α) (hw : ItineraryWeight m w (Real.exp α) G) (hG : 1 ≤ G)
    (hH : 0 ≤ H) (hL : FrameBound L H) (hR : FrameBound R H)
    (hp : ProjectionGap m L R p η) (hη : 0 < η)
    {g : Fin M → Plane} {d : m.Ends S} {r : m.States S} (hN : 0 ≤ N)
    (hg : JumpBound m w g N) (hd : EndBound m I α w d N) (hr : StepBound m I α w r N) :
    ‖rhs m I L R α (kept m w) p g d r‖ ≤ rhsConstant H G α η * N := by
  have hc : 0 ≤ rhsConstant H G α η :=
    le_trans (by positivity : 0 ≤ H * (Real.exp α)^2) (le_max_left _ _)
  apply pack_bound (mul_nonneg hc hN)
  · intro e i hi
    exact (encode_bound ha hw hH hL hR hN hr e i hi).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hN)
  · apply corner_bound I
    · intro e f hf
      have hh : H * G * N ≤ rhsConstant H G α η * N :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hN
      obtain ⟨he,hf⟩ := gap_bound I hw hG hH hR hN hg e f hf
      exact ⟨he.trans hh,hf.trans hh⟩
    · intro e j
      have hh := hp.targets_bound hη hw hG hN hd e j
      rw [mul_div_right_comm] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hN)

section Continuity

variable {W : Type*} [TopologicalSpace W] {P : W → Forms m S} {D : W → m.Ends S}
    {g : W → Fin M → Plane} {r : W → m.States S}

omit [∀ k, Fintype (S k)] in
theorem gap_continuous (I : ∀ k, S k) (R : Frames S)
    (m : Layout K (Fin M)) (hg : Continuous g) :
    Continuous (fun t => gap m I R (g t)) := by
  apply continuous_pi
  intro e
  exact (R (m.kind e) (I (m.kind e))).symm.continuous.comp ((continuous_apply e).comp hg)

theorem rhs_continuous (I : ∀ k, S k) (α : ℝ) (hw : ∀ e i, 0 < w e i)
    (hP : Continuous P) (hg : Continuous g) (hD : Continuous D) (hr : Continuous r)
    (hη : 0 < η) (hp : ∀ t, ProjectionGap m L R (P t) η) :
    Continuous (fun t => rhs m I L R α w (P t) (g t) (D t) (r t)) :=
  pack_continuous m ((encode_continuous m I L R α w).comp hr)
    (corner_continuous m I w (gap_continuous I R m hg)
      (targets_continuous I α hw hP hD hη hp))

end Continuity

end Kirchhoff.Weights.Inverse
