module

public import Kirchhoff.Gevrey.CausalAngles

@[expose] public section

/-!
# From causal angle tests to lower bounds on retained bands

Only retained tests are meaningful in a finite problem. To apply Xu's
infinite band-product lemma without inventing missing future phases, put
identity factors outside the retained chronology and declare the unused
marks elliptic. Every non-adjacent gap in this auxiliary model ends at an
incoming hyperbolic half-stay inside the retained part. The actual real
turns are absorbed into its fixed half factors. All auxiliary powers have
exponent zero.

The imported segment and direction estimates are from Jianuo Xu,
`Kirchhoff/Cascade/BandLimit.lean` and `Directions.lean`,
revision 4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.Gevrey.Causal

open Cascade Cascade.BandLimit Cascade.Directions
open Cascade.Products (segment segment_succ)
open Cascade.BandLimit.Model (travel width size first)
open Finset
open scoped Classical InnerProduct

/-- Marks at the terminal cutoff have a retained incoming half. -/
def retained (N : ℕ) (i : Label) (m : ℕ) : Prop := i.1 ≤ N ∧ m ≤ 4*N

def cut (M : Model) (x : Run) : Model where
  H i m := M.H i m ∧ retained x.cutoff i m
  U _ _ := 1
  D i r := if retained x.cutoff i (halfMark r) then half M x.phase i r else 1
  v := M.v
  w := M.w

variable {M : Model} {K m r s a b : ℕ} {i : Label} {x : Run} {d : BandSide}

theorem gap_original (g : Gap (bands K) (cut M x).H i r s) :
    Gap (bands K) M.H i r s := by
  refine ⟨g.lt, g.covered, g.left.1, g.right.1, ?_⟩
  intro j hj hj' he
  exact g.between j hj hj' ⟨he, g.right.2.1, (show halfMark j ≤ halfMark s by
    unfold halfMark; omega).trans g.right.2.2⟩

/-- A right endpoint of a test is an odd half-index, so the extra
outgoing half at the terminal mark cannot create a test. -/
theorem test_original (g : WaitingTest (bands K) (cut M x).H m i r s) :
    WaitingTest (trimBands K x.cutoff) M.H m i r s := by
  refine test_trim_iff.mpr ⟨g.right.2.1, ?_, gap_original g.toGap, g.inside, g.last⟩
  have hs := g.test_mark.2
  have h := g.right.2.2
  unfold halfMark at h
  omega

theorem cut_factor (M : Model) (x : Run) (n : ℕ → ℕ) (i : Label) (r : ℕ) :
    (cut M x).factor n i r =
      if retained x.cutoff i (halfMark r) then half M x.phase i r else 1 := by
  by_cases hr : retained x.cutoff i (halfMark r)
  · by_cases hh : M.H i (halfMark r)
    · simp [Model.factor, cut, hr, hh, half]
    · simp [Model.factor, cut, hr, hh]
  · simp [Model.factor, cut, hr]

theorem cut_segment (M : Model) (x : Run) (n : ℕ → ℕ) (i : Label)
    (h : ∀ j, a ≤ j → j < a+b → retained x.cutoff i (halfMark j)) :
    segment ((cut M x).factor n i) a b = segment (half M x.phase i) a b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [segment_succ, segment_succ, cut_factor, ite_eq_left (h _ (by omega) (by omega)),
      ih (fun j hj hj' => h j hj (by omega))]

theorem travel_cut (M : Model) (x : Run) (n : ℕ → ℕ) (hi : i.1 ≤ x.cutoff) (d : BandSide) :
    travel ((cut M x).factor n i) K x.cutoff i d =
      travel (half M x.phase i) K x.cutoff i d := by
  unfold Model.travel
  rw [cut_segment M x n i]
  intro j hj hj'
  refine ⟨hi, ?_⟩
  have h₀ : introEdge i ≤ 4 * i.1 := Nat.sub_le _ _
  cases d with
  | past =>
    simp only [first, size, past_card] at hj hj'
    unfold halfMark
    omega
  | future =>
    simp only [first, size, future_card] at hj hj'
    unfold halfMark
    omega

/-- At a surviving test the auxiliary incoming vector contains exactly
the first half of the real turn. -/
theorem cut_input (g : WaitingTest (bands K) (cut M x).H m i r s) :
    (cut M x).incoming m (i,r,s) (fun _ => 0) =
      Elliptic.turn (Elliptic.J (M.U i m)) (x.phase i (2*m-1))
        (input M x.phase m (i,r,s)) := by
  have hret := g.right.2
  have h := g.inside
  unfold Inside at h
  have he := (test_original g).mark_elliptic
  have hkeep : ∀ j, j ≤ s → retained x.cutoff i (halfMark j) :=
    fun j hj => ⟨hret.1, (show halfMark j ≤ halfMark s by unfold halfMark; omega).trans hret.2⟩
  dsimp only [Model.incoming]
  rw [cut_segment M x _ i (fun j _ hj' => hkeep _ (by omega))]
  have hd : (cut M x).D i (2*m-1) = half M x.phase i (2*m-1) :=
    ite_eq_left (hkeep _ (by omega))
  rw [hd, half_in x.phase he h.1]
  rfl

theorem cut_output (g : WaitingTest (bands K) (cut M x).H m i r s) :
    (cut M x).outgoing m (i,r,s) =
      M.outgoing m (i,r,s) ∘L Elliptic.turn (Elliptic.J (M.U i m)) (x.phase i (2*m)) := by
  have hret := g.right.2
  have h := g.inside
  unfold Inside at h
  have he := (test_original g).mark_elliptic
  have hkeep : retained x.cutoff i (halfMark (2*m)) :=
    ⟨hret.1, (show halfMark (2*m) ≤ halfMark s by unfold halfMark; omega).trans hret.2⟩
  have hd : (cut M x).D i (2*m) = half M x.phase i (2*m) := ite_eq_left hkeep
  dsimp only [Model.outgoing]
  rw [hd, half_out x.phase he]
  rfl

namespace Constants

variable (c : Constants M K)

def floor := min c.lower (c.margin / c.B^2)

theorem floor_pos : 0 < c.floor :=
  lt_min c.lower_pos (div_pos c.margin_pos (sq_pos_of_pos c.pos))

theorem floor_le : c.floor ≤ c.d := (min_le_left ..).trans c.lower_le

theorem floor_one : c.floor ≤ 1 := c.floor_le.trans c.nominal.one

theorem cut_bounds (x : Run) : (cut M x).Bounds K c.floor := by
  have hfixed : ∀ i r, r/2 ∈ bands K i → ¬(cut M x).H i (halfMark r) →
      Lower c.floor ((cut M x).D i r) := by
    intro i r hr hh
    by_cases h : retained x.cutoff i (halfMark r)
    · have he : ¬M.H i (halfMark r) := fun he => hh ⟨he,h⟩
      have heq : (cut M x).D i r = half M x.phase i r := ite_eq_left h
      rw [heq]
      exact (c.half_lower _ hr he).mono (min_le_left ..)
    · have heq : (cut M x).D i r = 1 := ite_eq_right h
      rw [heq]
      exact Lower.one.mono c.floor_one
  refine ⟨c.floor_pos, c.floor_one, ?_, hfixed, ?_, ?_⟩
  · intro i r hr hh
    exact c.floor_le.trans (c.nominal.hyp i r hr hh.1)
  · intro i r hr hh n
    rw [cut_factor]
    exact hfixed i r hr hh
  · intro i r g
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c.floor_le (norm_nonneg _))
      (norm_nonneg _)).trans (c.nominal.adjacent i r (gap_original g))

/-- Passing every surviving test suffices for the infinite-model lemma. -/
theorem cut_passed
    (h : ∀ m, ∀ t ∈ finiteTests K x.cutoff M.H m, Pass M c.margin x m t) :
    (cut M x).Passed K c.floor (fun _ => 0) := by
  rintro m ⟨i,r,s⟩ ht
  have g := mem_waitingTests.mp ht
  have hg := test_original g
  have htest := h m (i,r,s) (mem_finiteTests.mpr hg)
  have hm := g.both_halves.2.2
  obtain ⟨hh, hB⟩ := c.ell_at hm hg.mark_elliptic
  let A := Elliptic.J (M.U i m)
  let v := input M x.phase m (i,r,s)
  let w := M.outgoing m (i,r,s)
  let T := Elliptic.turn A (x.phase i (2*m))
  let S := Elliptic.turn A (x.phase i (2*m-1))
  have hw : ‖w ∘L T‖ ≤ ‖w‖ * c.B := (w.opNorm_comp_le T).trans
    (mul_le_mul_of_nonneg_left ((Elliptic.norm_turn_le ..).trans hB) (norm_nonneg _))
  have hv : ‖S v‖ ≤ c.B * ‖v‖ := (S.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((Elliptic.norm_turn_le ..).trans hB) (norm_nonneg _))
  have hlo : c.floor * c.B^2 ≤ c.margin :=
    (le_div_iff₀ (sq_pos_of_pos c.pos)).mp (min_le_right ..)
  have hturn : Elliptic.turn A (full x.phase i m) = T * S :=
    Elliptic.turn_add (hh.J_sq finrank_euclideanSpace_fin) _ _
  have hb := c.pos
  have hf := c.floor_pos
  dsimp only [Elliptic.Crosses]
  rw [cut_input g, cut_output g, pow_zero, mul_one]
  change c.floor * ‖w ∘L T‖ * ‖S v‖ ≤ |w ((T * S) v)|
  rw [← hturn]
  refine le_trans ?_ htest
  calc
    _ ≤ c.floor * (‖w‖ * c.B) * (c.B * ‖v‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hw hf.le) hv (norm_nonneg _) (by positivity)
    _ = (c.floor * c.B^2) * ‖w‖ * ‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlo (norm_nonneg _)) (norm_nonneg _)

def bandFloor := c.floor ^ (2 * width K)

theorem bandFloor_pos : 0 < c.bandFloor := pow_pos c.floor_pos _

theorem travel_lower
    (h : ∀ m, ∀ t ∈ finiteTests K x.cutoff M.H m, Pass M c.margin x m t)
    (hi : i.1 ≤ x.cutoff) (d : BandSide) :
    c.bandFloor ≤ ‖travel (half M x.phase i) K x.cutoff i d‖ := by
  rw [← travel_cut M x (fun _ => 0) hi d]
  exact (c.cut_bounds x).travel_lower (c.cut_passed h) x.cutoff i d

end Constants

/-- No angular tests are needed for the endpoint direction of a nonempty band. -/
theorem travel_defect {e : Plane} (p : Phases) {N : ℕ} (he : ‖e‖ = 1)
    (hi : M.Inner i d e) (hn : size K N i d ≠ 0) :
    defect (travel (half M p i) K N i d) e = 0 := by
  let A : Model := {M with U := fun _ _ => 1, D := half M p}
  have hA : A.Inner i d e := by cases d <;> exact hi
  have hsame : A.factor (fun _ => 0) i = half M p i := by
    funext r
    by_cases hh : M.H i (halfMark r)
    · simp [A, Model.factor, hh, half]
    · simp [A, Model.factor, hh]
  rw [← hsame]
  exact hA.travel_defect he hn _

/-- The robust lower bound is accompanied by the projected row bound
needed to remove the clipping. A sign of modulus one absorbs the
hyperbolic signs in a signed normalized product. -/
theorem projected {Q : Op} {σ b : ℝ} {e : Plane}
    (hQ : 4 * b ≤ ‖travel (half M x.phase i) K x.cutoff i d‖)
    (hs : |σ| = 1) (he : ‖e‖ = 1) (hi : M.Inner i d e)
    (hn : size K x.cutoff i d ≠ 0)
    (happrox : ‖σ • Q - travel (half M x.phase i) K x.cutoff i d‖ ≤ b) :
    2 * b ≤ ‖(Q†) e‖ ∧
    ‖defect Q e‖ ≤ ‖σ • Q - travel (half M x.phase i) K x.cutoff i d‖ := by
  have hdef := norm_defect (σ • Q - travel (half M x.phase i) K x.cutoff i d) he
  rw [defect_sub, travel_defect _ he hi hn, sub_zero, defect_smul, norm_smul,
    Real.norm_eq_abs, hs, one_mul] at hdef
  have hdist := norm_sub_norm_le (travel (half M x.phase i) K x.cutoff i d) (σ • Q)
  rw [norm_sub_rev, norm_smul, Real.norm_eq_abs, hs, one_mul] at hdist
  exact ⟨by linarith only [hQ, happrox, hdef, hdist, norm_le_pull_add_defect Q he], hdef⟩

namespace Constants

variable (c : Constants M K)

/-- This is fixed before solving any of the clipped problems. -/
def clipFloor := c.bandFloor / 4

theorem clipFloor_pos : 0 < c.clipFloor := div_pos c.bandFloor_pos (by norm_num)

theorem clipFloor_small : c.clipFloor ≤ 1/4 :=
  div_le_div_of_nonneg_right (pow_le_one₀ c.floor_pos.le c.floor_one) (by norm_num)

theorem protects {base : ℕ → ℕ} {runs : Set Run} (h : Comparison M K base runs c.tolerance) :
    ∃ n : ℕ → ℕ, Window K base n ∧
      ∀ x ∈ runs, x.count = n →
        (∀ m, ∀ t ∈ finiteTests K x.cutoff M.H m, Pass M c.margin x m t) ∧
          ∀ i : Label, i.1 ≤ x.cutoff → ∀ d : BandSide,
            4 * c.clipFloor ≤ ‖travel (half M x.phase i) K x.cutoff i d‖ := by
  obtain ⟨n,hw,hp⟩ := c.choose h
  refine ⟨n, hw, ?_⟩
  intro x hx he
  have hs : ∀ m, ∀ t ∈ finiteTests K x.cutoff M.H m, Pass M c.margin x m t :=
    fun m => hp m x hx (he.symm ▸ hw) (fun j _ => congrFun he j)
  refine ⟨hs, fun i hi d => ?_⟩
  rw [clipFloor, mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  exact c.travel_lower hs hi d

end Constants

/-- The test margin, comparison tolerance and clipping floor are all
independent of the base clock, the clipping scale used to construct
the runs, the cutoff and the solutions inside a cutoff. -/
theorem select_bands (h : M.FiniteTypes K) :
    ∃ ε c b : ℝ, 0 < ε ∧ 0 < c ∧ 0 < b ∧ b ≤ 1/4 ∧
      ∀ (base : ℕ → ℕ) (runs : Set Run), Comparison M K base runs ε →
      ∃ n : ℕ → ℕ, Window K base n ∧
        ∀ x ∈ runs, x.count = n →
          (∀ m, ∀ t ∈ finiteTests K x.cutoff M.H m, Pass M c x m t) ∧
            ∀ i : Label, i.1 ≤ x.cutoff → ∀ d : BandSide,
              4 * b ≤ ‖travel (half M x.phase i) K x.cutoff i d‖ := by
  obtain ⟨c⟩ := constants h
  exact ⟨c.tolerance,c.margin,c.clipFloor,c.tolerance_pos,c.margin_pos,
    c.clipFloor_pos,c.clipFloor_small, fun _ _ => c.protects⟩

end Kirchhoff.Gevrey.Causal
