module

public import Kirchhoff.Cascade.NetworkInverse

@[expose] public section

/-!
# Continuous corrections at a fixed internal radius

Use the finite profile list and the uniform network inverse of the
Kirchhoff cascade. All edges have one common internal radius. Exterior
coordinates carry an additional exponential weight measured from the cut.
The prescribed jumps as well as the slope forms may vary with the trial.
-/

noncomputable section

namespace Kirchhoff.Gevrey.ActiveInverse

open Cascade Cascade.UniformInverse Cascade.Wiring Filter
open scoped Classical

variable {K : Type*} {S : K → Type*} [∀ k, Fintype (S k)]
    {N : ℕ} {w : ℕ → ℕ} {kind : Edge N → K}
    {I : ∀ k, S k} {L R : Frames S} {α μ η H : ℝ}
    {A : ∀ k, ℤ → Operator (S k)}

@[simp] theorem unitScale_zero (J : ℕ) (e : Edge N) : unitScale 0 J e = 1 := by
  simp [unitScale, δ]

omit [∀ k, Fintype (S k)] in
theorem width_zero (I : ∀ k, S k) (e : Edge N) (i : ℤ) (j : S (kind e)) :
    width I 0 0 0 kind e i j = 1 := by
  simp [width, Profile.weight, Profile.exponent]

omit [∀ k, Fintype (S k)] in
theorem corner_continuous_param {X : Type*} [TopologicalSpace X]
    (I : ∀ k, S k) {g : X → Edge N → Plane} {d : X → Ends kind S}
    (hg : Continuous g) (hd : Continuous d) :
    Continuous (fun t => corner I 0 0 (g t) (d t)) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro j
  by_cases hj : j = I (kind e)
  · simp only [corner, ite_eq_left hj, unitScale_zero, div_one]
    apply Continuous.prodMk
    · split
      · exact ((continuous_apply e).comp hg).fst
      · exact continuous_const
    · split
      · exact ((continuous_apply (previous e)).comp hg).snd.neg
      · exact continuous_const
  · simp only [corner, ite_eq_right hj]
    exact (continuous_apply j).comp ((continuous_apply e).comp hd)

omit [∀ k, Fintype (S k)] in
theorem adaptedGap_continuous (I : ∀ k, S k) (R : Frames S) (kind : Edge N → K) :
    Continuous (adaptedGap I R kind) := by
  apply continuous_pi
  intro e
  exact (R (kind e) (I (kind e))).symm.continuous.comp (continuous_apply e)

/-- Free the scalar radius from the clock and allow all corner data to
depend continuously on the parameter, including the internal jumps. -/
theorem scaledSolve [Finite K]
    (hA : ∀ k, Regular (A k)) (I : ∀ k, S k) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (w : ℕ → ℕ) (kind : Edge N → K), (∀ m, n ≤ w m) →
    ∀ (X : Type*) [TopologicalSpace X] (z d : X → Ends kind S)
      (g : X → Edge N → Plane) (r : X → Table w kind S) (b : ℝ),
    Continuous z → Continuous d → Continuous g → Continuous r → 0 ≤ b →
    (∀ t e j, j ≠ I (kind e) → ‖z t e j‖ ≤ 1) →
    (∀ t e j, j ≠ I (kind e) → ‖d t e j‖ ≤ b) →
    (∀ t (e f : Edge N), f.val = e.val+1 → ‖g t e‖ ≤ b) →
    (∀ t (e : Edge N) (i : Times w e), i.val ≠ -(w e.val:ℤ) → ‖r t e i‖ ≤ b) →
    ∃ x : X → Table w kind S, Continuous x ∧ ∀ t,
      Recurrence A (r t) (x t) ∧
      Rows I 0 0 (z t) (corner I 0 0 (g t) (d t)) (x t) ∧ ‖x t‖ ≤ C * b := by
  obtain ⟨n,C,hC,hs⟩ := uniform_solve hA (Real.exp_pos 0).le
  refine ⟨n,C,hC,?_⟩
  intro N w kind hw X _ z d g r b hz hd hg hr hb hzb hdb hgb hrb
  let P := fun t => boundary I w 0 0 (z t)
  let u := fun t => corner I 0 0 (g t) (d t)
  let y := fun t => pack (r t) (u t)
  have hP : Continuous P := (boundary_continuous I w 0 0).comp hz
  have hP' : ∀ t, ‖P t‖ ≤ Real.exp 0 :=
    fun t => boundary_bound I w le_rfl 0 _ (hzb t)
  have hy : Continuous y := pack_continuous hr (corner_continuous_param I hg hd)
  have hy' (t : X) : ‖y t‖ ≤ b := by
    refine pack_bound hb (hrb t) (corner_bound I hb ?_ (hdb t))
    intro e f hef
    simpa only [unitScale_zero, min_self, div_one] using hgb t e f hef
  obtain ⟨x,hx,hx'⟩ := hs (Edge N) (layout w kind) (long_of_waits kind hw)
    X P y hP' hP hy
  refine ⟨x,hx,fun t => ⟨?_,?_,(hx' t).2.1.trans (mul_le_mul_of_nonneg_left (hy' t) hC.le)⟩⟩
  · intro e i j hij
    exact (step_of_matrix (hx' t).1 hij).trans (pack_step (r t) (u t) hij)
  · have he := rows_of_matrix (I := I) (z := z t) (J := 0) (κ := 0) (hx' t).1
    have hu : (fun e => y t e (first _ _)) = u t := funext (pack_first _ _)
    rw [hu] at he
    exact he

/-- All statements in original phase coordinates, with a common internal
radius ε and exterior radius ε exp(-α distance). -/
structure Solution (I : ∀ k, S k) (L R : Frames S) (α ε : ℝ)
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
    ‖sample u s j‖ ≤ ε * Profile.weight α (external I (kind s.1)) (time s).val j


theorem decode_small (I : ∀ k, S k) (α : ℝ) (hH : 0 ≤ H)
    (hL : FrameBound L H) (hR : FrameBound R H)
    {ε : ℝ} {x : Table w kind S} (hx : H * ‖x‖ ≤ ε)
    (s : Trial.Node N w) (j : S (kind s.1)) :
    ‖sample (decode I L R α 0 0 x) s j‖ ≤
      ε * Profile.weight α (external I (kind s.1)) (time s).val j := by
  have hpos := (width_pos I α 0 0 s.1 (time s).val j).le
  rw [sample, decode_apply, norm_smul, Real.norm_of_nonneg hpos]
  have hf := (hL.local_bound hR (kind s.1) (time s).val j (x s.1 (time s) j)).1
  have hb := hf.trans ((mul_le_mul_of_nonneg_left
    ((norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans (norm_le_pi_norm x _))) hH).trans hx)
  refine (mul_le_mul_of_nonneg_left hb hpos).trans_eq ?_
  rw [width, unitScale_zero, one_mul, mul_comm]

/-- For any common internal radius, data no larger than ρ times the
receiving radii give a continuous solution in the prescribed tube. The
two constants depend only on the finite list, α and the form margin. -/
theorem solve [Finite K]
    (hA : ∀ k, TrivialKernel (A k))
    (hL : ∀ k, Profile.AtMark (A k) (block (L k)) atBot μ)
    (hR : ∀ k, Profile.AtMark (A k) (block (R k)) atTop μ)
    (hα : 0 ≤ α) (hμ : α < μ) (hη : 0 < η) (I : ∀ k, S k) :
    ∃ n : ℕ, ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (N : ℕ) (w : ℕ → ℕ) (kind : Edge N → K), (∀ m, n ≤ w m) → Shared I L R kind →
    ∀ (X : Type*) [TopologicalSpace X] (p : X → Forms kind S) (d : X → Ends kind S)
      (g : X → Edge N → Plane) (r : X → Table w kind S) (ε : ℝ),
    Continuous p → Continuous d → Continuous g → Continuous r → 0 ≤ ε →
    (∀ t, ProjectionGap I L R (p t) η) → (∀ t, EndBound I w α 0 0 (d t) (ρ * ε)) →
    (∀ t, JumpBound 0 0 (g t) (ρ * ε)) → (∀ t, ResidualBound I α 0 0 (r t) (ρ * ε)) →
    ∃ u : X → Table w kind S, Continuous u ∧ ∀ t,
      Solution I L R α ε A (p t) (d t) (g t) (r t) (u t) := by
  obtain ⟨n,C,hC,hs⟩ := scaledSolve (regular_profiles hA hL hR hα hμ I) I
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
  intro N w kind hw hc X _ p d g r ε hp hd hg hr hε hpg hdb hgb hrb
  have hρε := mul_nonneg hρ.le hε
  have hja (t : X) (e f : Edge N) (hef : f.val = e.val+1) :
      ‖adaptedGap I R kind (g t) e‖ ≤ H * (ρ * ε) := by
    simpa only [unitScale_zero, min_self, div_one] using
      adaptedGap_bound (kind := kind) I 0 0 hH.le hR' (hgb t) hef
  obtain ⟨x,hx,hx'⟩ := hs N w kind hw X
    (fun t => slopes I L R (p t))
    (fun t => targets I L R w α 0 0 (p t) (d t))
    (fun t => adaptedGap I R kind (g t))
    (fun t => encode I L R α 0 0 (r t)) (H * (ρ * ε))
    (slopes_continuous hp hη hpg) (targets_continuous w α 0 0 hp hd hη hpg)
    ((adaptedGap_continuous I R kind).comp hg)
    ((encode_continuous I L R α 0 0).comp hr) (mul_nonneg hH.le hρε)
    (fun t => (hpg t).slope_bound hη)
    (fun t => (hpg t).target_bound hη (le_max_right _ _) hρε (hdb t)) hja
    (fun t => encode_bound I α 0 0 hρε hH.le hL' hR' (hrb t))
  refine ⟨fun t => decode I L R α 0 0 (x t), (decode_continuous I L R α 0 0).comp hx, ?_⟩
  intro t
  obtain ⟨hrc,hrow,hb⟩ := hx' t
  refine ⟨unscale I α 0 0 hrc,
    fun _ _ hef => hrow.physical_join α hc hef,
    hrow.physical_lines (hpg t) hη,
    fun _ he => hrow.physical_left α he,
    fun _ he => hrow.physical_right α he,
    decode_small I α hH.le hL' hR' ?_⟩
  apply (mul_le_mul_of_nonneg_left hb hH.le).trans_eq
  rw [← mul_assoc H ρ, ← mul_assoc C, ← mul_assoc H, htol, one_mul]

end Kirchhoff.Gevrey.ActiveInverse
