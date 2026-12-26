module

public import Kirchhoff.Cascade.PhysicalRows

@[expose] public section

/-!
# The uniform physical correction on all edges

Exterior lines are imposed using the physical scalar forms. On the
right their unstable coefficients stay away from zero. On the left
their stable coefficients do. The resulting slope bounds suffice for
the uniform inverse, with the same constants for all trial tables.
-/

noncomputable section

namespace Kirchhoff.Cascade.Wiring

open UniformInverse Filter
open scoped Classical

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)]
    {N : ℕ} {w : ℕ → ℕ} {kind : Edge N → K}

abbrev Forms (kind : Edge N → K) (S : K → Type*) :=
  ∀ e : Edge N, S (kind e) → (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ)

variable (I : ∀ k, S k) (L R : Frames S)

/-- Uniform transversality to the outgoing coordinate at each exterior
end. The order of the two components is right, left. -/
def ProjectionGap (p : Forms kind S) (η : ℝ) : Prop :=
  ∀ (e : Edge N) (j : S (kind e)), j ≠ I (kind e) →
    η ≤ |(p e j).1 (R (kind e) j (1,0))| ∧
    |(p e j).1 (R (kind e) j (0,1))| ≤ |(p e j).1 (R (kind e) j (1,0))| ∧
    η ≤ |(p e j).2 (L (kind e) j (0,1))| ∧
    |(p e j).2 (L (kind e) j (1,0))| ≤ |(p e j).2 (L (kind e) j (0,1))|

def EndBound (w : ℕ → ℕ) (α κ : ℝ) (J : ℕ) (d : Ends kind S) (ρ : ℝ) : Prop :=
  ∀ (e : Edge N) (j : S (kind e)), j ≠ I (kind e) →
    |(d e j).1| ≤ width I α κ J kind e ((w (e.val+1):ℤ)+1) j * ρ ∧
    |(d e j).2| ≤ width I α κ J kind e (-(w e.val:ℤ)) j * ρ

def slopes (p : Forms kind S) : Ends kind S :=
  fun e j => if j = I (kind e) then 0 else
    (-(p e j).1 (R (kind e) j (0,1)) / (p e j).1 (R (kind e) j (1,0)),
     -(p e j).2 (L (kind e) j (1,0)) / (p e j).2 (L (kind e) j (0,1)))

def targets (w : ℕ → ℕ) (α κ : ℝ) (J : ℕ)
    (p : Forms kind S) (d : Ends kind S) : Ends kind S :=
  fun e j => if j = I (kind e) then 0 else
    ((d e j).1 / (width I α κ J kind e ((w (e.val+1):ℤ)+1) j * (p e j).1 (R (kind e) j (1,0))),
     (d e j).2 / (width I α κ J kind e (-(w e.val:ℤ)) j * (p e j).2 (L (kind e) j (0,1))))

variable {I L R} {α κ ρ η H : ℝ} {J : ℕ} {p : Forms kind S} {d : Ends kind S}


omit [∀ k, Fintype (S k)] in
theorem ProjectionGap.nonzero (h : ProjectionGap I L R p η) (hη : 0 < η)
    (e : Edge N) (j : S (kind e)) (hj : j ≠ I (kind e)) :
    (p e j).1 (R (kind e) j (1,0)) ≠ 0 ∧
    (p e j).2 (L (kind e) j (0,1)) ≠ 0 := by
  obtain ⟨hr,_,hl,_⟩ := h e j hj
  exact ⟨abs_pos.mp (hη.trans_le hr), abs_pos.mp (hη.trans_le hl)⟩

omit [∀ k, Fintype (S k)] in
theorem ProjectionGap.slope_bound (h : ProjectionGap I L R p η) (hη : 0 < η)
    (e : Edge N) (j : S (kind e)) (hj : j ≠ I (kind e)) :
    ‖slopes I L R p e j‖ ≤ 1 := by
  obtain ⟨hr,hr',hl,hl'⟩ := h e j hj
  simp only [slopes, ite_eq_right hj, Prod.norm_def, Real.norm_eq_abs, abs_div, abs_neg]
  exact max_le ((div_le_one (hη.trans_le hr)).2 hr') ((div_le_one (hη.trans_le hl)).2 hl')

private theorem quotient_bound {a c y : ℝ} (ha : 0 < a) (hη : 0 < η)
    (hH : η⁻¹ ≤ H) (hρ : 0 ≤ ρ) (hc : η ≤ |c|) (hy : |y| ≤ a * ρ) :
    |y / (a*c)| ≤ H * ρ := by
  rw [abs_div, abs_mul, abs_of_pos ha, div_le_iff₀ (mul_pos ha (hη.trans_le hc))]
  have hh : 1 ≤ H * |c| := calc
    1 = η⁻¹ * η := (inv_mul_cancel₀ hη.ne').symm
    _ ≤ H * |c| := mul_le_mul hH hc hη.le ((inv_pos.mpr hη).le.trans hH)
  calc
    |y| ≤ a*ρ := hy
    _ ≤ a*ρ*(H*|c|) := le_mul_of_one_le_right (mul_nonneg ha.le hρ) hh
    _ = H*ρ*(a*|c|) := by ring

omit [∀ k, Fintype (S k)] in
theorem ProjectionGap.target_bound (h : ProjectionGap I L R p η) (hη : 0 < η)
    (hH : η⁻¹ ≤ H) (hρ : 0 ≤ ρ) (hd : EndBound I w α κ J d ρ)
    (e : Edge N) (j : S (kind e)) (hj : j ≠ I (kind e)) :
    ‖targets I L R w α κ J p d e j‖ ≤ H * ρ := by
  obtain ⟨hr,_,hl,_⟩ := h e j hj
  obtain ⟨hr',hl'⟩ := hd e j hj
  simp only [targets, ite_eq_right hj, Prod.norm_def, Real.norm_eq_abs]
  exact max_le (quotient_bound (width_pos _ _ _ _ _ _ _) hη hH hρ hr hr')
    (quotient_bound (width_pos _ _ _ _ _ _ _) hη hH hρ hl hl')


section Continuity

variable {W : Type*} [TopologicalSpace W] {P : W → Forms kind S} {D : W → Ends kind S}

omit [∀ k, Fintype (S k)] in
theorem slopes_continuous (hP : Continuous P) (hη : 0 < η)
    (hg : ∀ t, ProjectionGap I L R (P t) η) :
    Continuous (fun t => slopes I L R (P t)) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro j
  by_cases hj : j = I (kind e)
  · simp only [slopes, ite_eq_left hj]
    exact continuous_const
  have hp : Continuous (fun t => P t e j) :=
    (continuous_apply j).comp ((continuous_apply e).comp hP)
  simp only [slopes, ite_eq_right hj]
  exact ((hp.fst.clm_apply continuous_const).neg.div
      (hp.fst.clm_apply continuous_const) (fun t => ((hg t).nonzero hη e j hj).1)).prodMk
    ((hp.snd.clm_apply continuous_const).neg.div
      (hp.snd.clm_apply continuous_const) (fun t => ((hg t).nonzero hη e j hj).2))

omit [∀ k, Fintype (S k)] in
theorem targets_continuous (w : ℕ → ℕ) (α κ : ℝ) (J : ℕ)
    (hP : Continuous P) (hD : Continuous D) (hη : 0 < η)
    (hg : ∀ t, ProjectionGap I L R (P t) η) :
    Continuous (fun t => targets I L R w α κ J (P t) (D t)) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro j
  by_cases hj : j = I (kind e)
  · simp only [targets, ite_eq_left hj]
    exact continuous_const
  have hp : Continuous (fun t => P t e j) :=
    (continuous_apply j).comp ((continuous_apply e).comp hP)
  have hd : Continuous (fun t => D t e j) :=
    (continuous_apply j).comp ((continuous_apply e).comp hD)
  simp only [targets, ite_eq_right hj]
  exact (hd.fst.div (continuous_const.mul (hp.fst.clm_apply continuous_const))
      (fun t => mul_ne_zero (width_pos _ _ _ _ _ _ _).ne'
        ((hg t).nonzero hη e j hj).1)).prodMk
    (hd.snd.div (continuous_const.mul (hp.snd.clm_apply continuous_const))
      (fun t => mul_ne_zero (width_pos _ _ _ _ _ _ _).ne'
        ((hg t).nonzero hη e j hj).2))

end Continuity


private theorem form_apply (P : Plane →L[ℝ] ℝ) (E : Plane ≃L[ℝ] Plane) (a : ℝ) (v : Plane) :
    P (a • E v) = a * (P (E (1,0)) * v.1 + P (E (0,1)) * v.2) := by
  have hv : v = v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  conv => lhs; rw [hv]
  simp only [map_smul, map_add, smul_eq_mul]
  ring

/-- A projected physical line is a scalar graph in adapted coordinates.
The incoming component is unstable on the right, stable on the left. -/
theorem Rows.physical_lines {u : Table w kind S} {g : Edge N → Plane}
    (h : Rows I κ J (slopes I L R p) (corner I κ J g (targets I L R w α κ J p d)) u)
    (hp : ProjectionGap I L R p η) (hη : 0 < η)
    (e : Edge N) (j : S (kind e)) (hj : j ≠ I (kind e)) :
    (p e j).1 (decode I L R α κ J u e (last _ _) j) = (d e j).1 ∧
    (p e j).2 (decode I L R α κ J u e (first _ _) j) = (d e j).2 := by
  obtain ⟨hr,hl⟩ := hp.nonzero hη e j hj
  have hlin := h.line hj
  simp only [slopes, targets, ite_eq_right hj] at hlin
  rw [decode_last, decode_first, form_apply, form_apply, add_comm (_ * _) (_ * _)]
  exact ⟨(line_row (width_pos _ _ _ _ _ _ _) hr _ _ _).2 hlin.1,
    (line_row (width_pos _ _ _ _ _ _ _) hl _ _ _).2 hlin.2⟩

omit [∀ k, Fintype (S k)] in
theorem FrameBound.mono {H' : ℝ} (h : FrameBound L H) (hH : H ≤ H') :
    FrameBound L H' := by
  intro k j x
  have h' := mul_le_mul_of_nonneg_right hH (norm_nonneg x)
  exact ⟨(h k j x).1.trans h', (h k j x).2.trans h'⟩


/-- All finite equations, with the two homogeneous internal end
conditions, expressed in the physical chart. -/
structure PhysicalSolution (I : ∀ k, S k) (L R : Frames S) (α κ : ℝ) (J : ℕ)
    (A : ∀ k, ℤ → Operator (S k)) (p : Forms kind S) (d : Ends kind S)
    (g : Edge N → Plane) (r u : Table w kind S) : Prop where
  recurrence : Recurrence A r u
  joins : ∀ e f : Edge N, f.val = e.val + 1 →
    u e (last _ _) (I (kind e)) - u f (first _ _) (I (kind f)) = g e
  lines : ∀ (e : Edge N) (j : S (kind e)), j ≠ I (kind e) →
    (p e j).1 (u e (last _ _) j) = (d e j).1 ∧
    (p e j).2 (u e (first _ _) j) = (d e j).2
  initial : ∀ e : Edge N, e.val = 0 →
    ((L (kind e) (I (kind e))).symm (u e (first _ _) (I (kind e)))).2 = 0
  final : ∀ e : Edge N, e.val+1 = 4*N →
    ((R (kind e) (I (kind e))).symm (u e (last _ _) (I (kind e)))).1 = 0
  small : ∀ (s : Trial.Node N w) (j : S (kind s.1)),
    ‖sample u s j‖ ≤ unitScale κ J s.1 *
      Profile.weight α (external I (kind s.1)) (time s).val j


variable {μ : ℝ} {A : ∀ k, ℤ → Operator (S k)}

theorem regular_profiles
    (hA : ∀ k, TrivialKernel (A k))
    (hL : ∀ k, Profile.AtMark (A k) (block (L k)) atBot μ)
    (hR : ∀ k, Profile.AtMark (A k) (block (R k)) atTop μ)
    (hα : 0 ≤ α) (hμ : α < μ) (I : ∀ k, S k) (k : K) :
    Regular (conjugate (A k) (edgeFrame I L R α k)) := by
  change Regular (conjugate (A k)
    (Profile.weightedFrame α (external I k) (block (L k)) (block (R k))))
  rw [Profile.combined]
  have hpos := hα.trans_lt hμ
  refine Profile.regular hα hμ _ ((hA k).conjugate _ (Profile.frames_bounded _ _))
    ((hL k).tail hpos Profile.distance_left ?_) ((hR k).tail hpos Profile.distance_right ?_)
  · filter_upwards [eventually_lt_atBot (0:ℤ)] with i hi
    simp [Profile.frames, hi.le, show i+1 ≤ 0 by omega]
  · filter_upwards [eventually_gt_atTop (0:ℤ)] with i hi
    simp [Profile.frames, hi.not_ge, show ¬i+1 ≤ 0 by omega]


/-- A single tolerance for the physical forcing, gap and scalar data
works on all sufficiently long truncations of this list of profiles. -/
theorem solve [Finite K]
    (hA : ∀ k, TrivialKernel (A k))
    (hL : ∀ k, Profile.AtMark (A k) (block (L k)) atBot μ)
    (hR : ∀ k, Profile.AtMark (A k) (block (R k)) atTop μ)
    (hα : 0 ≤ α) (hμ : α < μ) (hκ : 0 ≤ κ) (hη : 0 < η) (I : ∀ k, S k) :
    ∃ n : ℕ, ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (N J : ℕ) (w : ℕ → ℕ) (kind : Edge N → K), (∀ m, n ≤ w m) → Shared I L R kind →
    ∀ (W : Type*) [TopologicalSpace W] (p : W → Forms kind S) (d : W → Ends kind S)
      (g : Edge N → Plane) (r : W → Table w kind S),
    Continuous p → Continuous d → Continuous r →
    (∀ t, ProjectionGap I L R (p t) η) → (∀ t, EndBound I w α κ J (d t) ρ) →
    JumpBound κ J g ρ → (∀ t, ResidualBound I α κ J (r t) ρ) →
    ∃ u : W → Table w kind S, Continuous u ∧ ∀ t,
      PhysicalSolution I L R α κ J A (p t) (d t) g (r t) (u t) := by
  obtain ⟨n,C,hC,hs⟩ := scaled_solve (regular_profiles hA hL hR hα hμ I) hκ I
  obtain ⟨H₀,hH₀,hL₀,hR₀⟩ := finite_frame_bound L R
  let H := max H₀ η⁻¹
  have hH : 0 < H := zero_lt_one.trans_le (hH₀.trans (le_max_left _ _))
  have hL' : FrameBound L H := hL₀.mono (le_max_left _ _)
  have hR' : FrameBound R H := hR₀.mono (le_max_left _ _)
  let ρ := (H * (C * H))⁻¹
  have hρ : 0 < ρ := inv_pos.mpr (mul_pos hH (mul_pos hC hH))
  have htol : H * (C * (H * ρ)) = 1 := by
    rw [← mul_assoc C, ← mul_assoc H, mul_inv_cancel₀ (mul_pos hH (mul_pos hC hH)).ne']
  refine ⟨n,ρ,hρ,?_⟩
  intro N J w kind hw hc W _ p d g r hp hd hr hpg hdb hg hrb
  obtain ⟨x,hx,hx'⟩ := hs N J w kind hw W
    (fun t => slopes I L R (p t))
    (fun t => targets I L R w α κ J (p t) (d t))
    (adaptedGap I R kind g)
    (fun t => encode I L R α κ J (r t)) (H * ρ)
    (slopes_continuous hp hη hpg) (targets_continuous w α κ J hp hd hη hpg)
    ((encode_continuous I L R α κ J).comp hr) (mul_pos hH hρ).le
    (fun t => (hpg t).slope_bound hη)
    (fun t => (hpg t).target_bound hη (le_max_right _ _) hρ.le (hdb t))
    (fun _ _ h => adaptedGap_bound I κ J hH.le hR' hg h)
    (fun t => encode_bound I α κ J hρ.le hH.le hL' hR' (hrb t))
  refine ⟨fun t => decode I L R α κ J (x t), (decode_continuous I L R α κ J).comp hx, ?_⟩
  intro t
  obtain ⟨hrc,hrow,hb⟩ := hx' t
  exact ⟨unscale I α κ J hrc,
    fun _ _ hef => hrow.physical_join α hc hef,
    hrow.physical_lines (hpg t) hη,
    fun _ he => hrow.physical_left α he,
    fun _ he => hrow.physical_right α he,
    decode_bound I α κ J hH.le hL' hR'
      ((mul_le_mul_of_nonneg_left hb hH.le).trans htol.le)⟩

end Kirchhoff.Cascade.Wiring
