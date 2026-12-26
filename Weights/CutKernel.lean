module

public import Weights.CutCommon

@[expose] public section

/-!
# The weighted variational kernel of a reference orbit

Multiplication by a slowly varying scalar weight turns a homogeneous
solution into a bounded solution with a small forcing. The forcing is
measured at the output point, so no estimate on the size of a derivative
matrix, or of its inverse, is needed.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference

open Set Filter Metric Modal Modal.Mark Cascade Cascade.MarkTemplates CutAssembly
open scoped Topology

section Kernel

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : ℤ → Y →L[ℝ] Y} {w : ℤ → ℝ} {q K : ℝ}

private theorem difference (hw : Bilateral.Admissible w q) (i : ℤ) :
    |w i - w (i-1)| ≤ (q-1) * w i := by
  have hprev := hw.prev i
  have hnext : w (i-1) ≤ q * w i := by simpa only [sub_add_cancel] using hw.next (i-1)
  rw [abs_le]
  constructor
  · linarith
  · rcases le_total (w i) (w (i-1)) with h | h
    · exact (sub_nonpos.mpr h).trans (mul_nonneg (sub_nonneg.mpr hw.one_le) (hw.pos i).le)
    · exact (show w i - w (i-1) ≤ (q-1)*w (i-1) by linarith).trans
        (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hw.one_le))

theorem weighted_kernel (h : Bilateral.HasInverse A (fun _ => 1) K)
    (hw : Bilateral.Admissible w q) (hsmall : K*(q-1) < 1)
    (x : ℤ → Y) (hb : Bilateral.Bounded w x) (he : ∀ i, x (i+1) = A i (x i)) :
    x = 0 := by
  let z : ℤ → Y := fun i => w i • x i
  let y : ℤ → Y := fun i => (w i - w (i-1)) • x i
  have hz (i : ℤ) : ‖z i‖ = w i * ‖x i‖ := by
    rw [show z i = w i • x i from rfl,norm_smul,Real.norm_of_nonneg (hw.pos _).le]
  let S := range (fun i => ‖z i‖)
  obtain ⟨M,hM⟩ := hb
  have hs : BddAbove S := by
    refine ⟨M, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact (hz i).trans_le (hM i)
  have hu (i : ℤ) : ‖z i‖ ≤ sSup S := le_csSup hs ⟨i,rfl⟩
  have hy (i : ℤ) : 1 * ‖y i‖ ≤ (q-1)*sSup S := by
    rw [one_mul,show y i = (w i - w (i-1)) • x i from rfl,norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (difference hw i) (norm_nonneg _)).trans ?_
    rw [mul_assoc,← hz]
    exact mul_le_mul_of_nonneg_left (hu i) (sub_nonneg.mpr hw.one_le)
  have he' (i : ℤ) : z (i+1) = A i (z i) + y (i+1) := by
    simp only [z,y,map_smul,he i,sub_smul]
    abel_nf
  obtain ⟨u,_,hu',huq⟩ := h.solve y _ hy
  have hun : z = u := huq z he' ⟨sSup S,fun i => by rw [one_mul]; exact hu i⟩
  have hlim : sSup S ≤ K * (q-1) * sSup S := by
    rw [mul_assoc]
    have hne : S.Nonempty := ⟨‖z 0‖,0,rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨i,rfl⟩
    rw [hun]
    simpa only [one_mul] using hu' i
  have hn : sSup S ≤ 0 := le_of_not_gt fun hpos =>
    (mul_lt_of_lt_one_left hpos hsmall).not_ge hlim
  funext i
  have hzero : w i • x i = 0 := norm_le_zero_iff.mp ((hu i).trans hn)
  exact (smul_eq_zero.mp hzero).resolve_left (hw.pos i).ne'

end Kernel

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}
    {P : System a f g β E y T} {X : Four m P} {δ D : ℝ}

/-- All edges and all nearby scalar and frequency parameters have a
trivial kernel even for solutions growing at the indicated rate. -/
theorem Room.zero_variation (H : Room X δ D) (hsmall : D * (Real.exp δ - 1) < 1)
    (r : Fin 4) {q : ℝ × ℝ} {z : Factors.Profile.Quad}
    (hq : q ∈ closedBall (β,E) δ) (hz : z ∈ closedBall (1 : Factors.Profile.Quad) δ)
    (ξ : ℤ → Chart r) (hb : ∃ C, ∀ i : ℤ, Real.exp (-δ * |(i:ℝ)|) * ‖ξ i‖ ≤ C)
    (he : let p := input a f g r (q,z)
      ∀ i, ξ (i+1) = fderiv ℝ (fun w => (P r).b.map (Cut.tag i) (p,w)) ((X r).x p i) (ξ i)) :
    ξ = 0 := by
  let p := input a f g r (q,z)
  have hp := H.inside r _ hq _ hz
  have hc := (X r).continued p (closedBall_subset_closedBall
    (half_le_self (X r).radius.le) hp)
  have hw := Bilateral.admissible_weight H.positive.le (le_refl (Real.exp δ)) 0
  have hs := (mul_le_mul_of_nonneg_right (H.bounds r).2 (sub_nonneg.mpr hw.one_le)).trans_lt hsmall
  refine weighted_kernel hc.inverse hw hs ξ ?_ ?_
  · simpa only [Bilateral.Bounded,Bilateral.weight,Int.cast_zero,sub_zero] using hb
  · intro i
    rw [← hc.toOrbit.fderiv_map i]
    exact he i

end Kirchhoff.Weights.CutReference
