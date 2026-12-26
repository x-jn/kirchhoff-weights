module

public import Kirchhoff.Slow.Variations

@[expose] public section

/-!
# The forced tangent equation at fixed detuning

The full difference operator along the matched orbit has a bounded inverse.
An arbitrary bounded forcing is propagated by the same finite blocks as the
variation. The affine terms cancel in differences. Constants for this result
are allowed to depend on the chosen positive detuning.
-/

noncomputable section

open BoundedContinuousFunction

namespace Kirchhoff.Slow.Matching

variable {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V]
variable {ε C : ℝ}

/-- A global two-row estimate gives a fixed point with a bound that vanishes
when the inhomogeneous term vanishes. -/
theorem solve_affine [CompleteSpace Z] [CompleteSpace V]
    (F : Z × V → Z × V)
    (h : ∀ x y, Rows ε C (x - y) (F x - F y)) (hs : Small ε C) :
    ∃ x, F x = x ∧ ‖x‖ ≤ 2 * ‖scale ε (F 0)‖ := by
  let c := ‖scale ε (F 0)‖ / ε
  have h₀ : Box ε c (F 0) := by
    rw [box_iff hs.pos]
    exact (div_mul_cancel₀ _ hs.pos.ne').symm.le
  have he : Estimates F ε (2 * c + 1) c C := ⟨h₀, fun x y _ _ => h x y⟩
  obtain ⟨x, ⟨_, hx⟩, _⟩ := he.existsUnique_fixedPoint hs (lt_add_one _)
  have hd := (h x 0).half hs
  rw [sub_zero, hx, scale_sub] at hd
  have hu : ‖x‖ ≤ ‖scale ε x‖ := by
    obtain ⟨hf, hv⟩ := (scale_le_iff hs.pos x _).mp le_rfl
    exact norm_prod_le_iff.mpr
      ⟨hf.trans (mul_le_of_le_one_left (norm_nonneg _) hs.le_one), hv⟩
  have ht := norm_le_norm_sub_add (scale ε x) (scale ε (F 0))
  exact ⟨x, hx, by linarith⟩

namespace System

variable [NormedSpace ℝ V] {S : System Z V} {M C₀ L H T K : ℝ}
  {x : Pair Z V}

/-- Coarse fixed-detuning amplification over a block. -/
def gain (ε L T : ℝ) : ℝ := (2 + ε * L) ^ ⌊T / ε⌋₊

theorem gain_one (he : 0 ≤ ε) (hL : 0 ≤ L) (T : ℝ) : 1 ≤ gain ε L T :=
  one_le_pow₀ (by linarith [mul_nonneg he hL])

namespace LocalBounds

variable (h : S.LocalBounds ε M C₀ L H T)
include h

theorem run_bound (he : 0 < ε) (x y : Pair Z V) (b : Path (Z × V)) (k : ℤ)
    {n : ℕ} (hn : n ≤ S.blocks.length k) :
    ‖S.run ε x y b k n‖ ≤ gain ε L T * (‖y‖ + ‖b‖) := by
  have hL := h.first
  have h₁ : 1 ≤ 2 + ε * L := by linarith [mul_nonneg he.le hL]
  have hh (j : ℕ) : ‖S.run ε x y b k j‖ ≤ (2 + ε * L) ^ j * (‖y‖ + ‖b‖) := by
    induction j with
    | zero =>
      rw [run, pow_zero, one_mul]
      exact (y.2.norm_coe_le_norm k).trans
        ((norm_snd_le y).trans (le_add_of_nonneg_right (norm_nonneg _)))
    | succ j ih =>
      let i := S.blocks.start k + j
      let R := (2 + ε * L) ^ j * (‖y‖ + ‖b‖)
      have hR : ‖y‖ + ‖b‖ ≤ R :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ h₁)
      have hz : ‖y.1 i‖ ≤ R := (y.1.norm_coe_le_norm _).trans
        ((norm_fst_le y).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans hR))
      have hb : ‖(b (i + 1)).2‖ ≤ R := (norm_snd_le _).trans
        ((b.norm_coe_le_norm _).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans hR))
      have hp : ‖(y.1 i, S.run ε x y b k j)‖ ≤ R := norm_prod_le_iff.mpr ⟨hz, ih⟩
      rw [run]
      refine (norm_add_le _ _).trans ((add_le_add
        ((S.slowDerivative ε x i).le_opNorm _ |>.trans
          (mul_le_mul (h.slow_bound he.le x i) hp (norm_nonneg _) (by positivity))) hb).trans_eq ?_)
      unfold R
      ring
  have hn' : n ≤ ⌊T / ε⌋₊ :=
    hn.trans (Nat.le_floor ((le_div_iff₀ he).mpr (h.duration k)))
  exact (hh n).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h₁ hn') (by positivity))

theorem through_bound (he : 0 < ε) (x y : Pair Z V) (b : Path (Z × V)) (i : ℤ) :
    ‖S.through ε x y b i‖ ≤ gain ε L T * (‖y‖ + ‖b‖) :=
  h.run_bound he x y b _ (S.blocks.offset_lt i).le

end LocalBounds

/-- Bounds for the extra source produced by the prescribed forcing. -/
structure ForcingBounds (S : System Z V) (ε R : ℝ) (x : Pair Z V) : Prop where
  fast : ∀ b i, ‖S.linearFast ε x 0 b i‖ ≤ R * ‖b‖
  slow : ∀ b k, ‖S.linearSlow ε x 0 b k‖ ≤ R * ‖b‖

def forcingCost (ε C₀ L T : ℝ) : ℝ :=
  C₀ * ε ^ 2 * gain ε L T + 1 + gain ε L T

theorem forcingCost_nonneg (he : 0 ≤ ε) (hc : 0 ≤ C₀) (hl : 0 ≤ L) (T : ℝ) :
    0 ≤ forcingCost ε C₀ L T := by
  have hg := zero_le_one.trans (gain_one he hl T)
  unfold forcingCost
  positivity

theorem LocalBounds.forcing (h : S.LocalBounds ε M C₀ L H T)
    (he : 0 < ε) (hx : Box ε M x) :
    S.ForcingBounds ε (forcingCost ε C₀ L T) x := by
  have hg := zero_le_one.trans (gain_one he.le h.first T)
  have hc := h.constant
  constructor
  · intro b i
    have ha := h.through_bound he x 0 b i
    rw [norm_zero, zero_add] at ha
    change ‖S.fastDerivative ε x i (0, S.through ε x 0 b i) + (b (i + 1)).1‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    have hb := (norm_fst_le _).trans (b.norm_coe_le_norm (i + 1))
    refine (add_le_add ((h.fast_slow_bound hx i _).trans
      (mul_le_mul_of_nonneg_left ha (by positivity))) hb).trans ?_
    unfold forcingCost
    nlinarith [mul_nonneg hg (norm_nonneg b)]
  · intro b k
    have ha := h.run_bound he x 0 b k le_rfl
    rw [norm_zero, zero_add] at ha
    change ‖S.run ε x 0 b k (S.blocks.length k) - S.D k 0‖ ≤ _
    rw [map_zero, sub_zero]
    exact ha.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (norm_nonneg _))

namespace ForcingBounds

variable {R : ℝ} (h : S.ForcingBounds ε R x) (ht : S.TangentBounds ε C x)

/-- Affine right side of the two equations for the retained variables. -/
def source (h : S.ForcingBounds ε R x) (ht : S.TangentBounds ε C x)
    (b : Path (Z × V)) (y : Pair Z V) : Pair Z V :=
  (ofNormedAddCommGroupDiscrete (fun i => S.linearFast ε x y b (i - 1))
    (C * ε ^ 2 * (‖y.1‖ + ‖y.2‖) + R * ‖b‖) (fun i => by
      refine (norm_le_norm_sub_add _ (S.linearFast ε x 0 b (i - 1))).trans ?_
      rw [linearFast_sub, sub_zero]
      exact add_le_add (ht.fast y _) (h.fast b _)),
   ofNormedAddCommGroupDiscrete (fun k => S.linearSlow ε x y b (k - 1))
    (C * (‖y.1‖ + ε * ‖y.2‖) + R * ‖b‖) (fun k => by
      refine (norm_le_norm_sub_add _ (S.linearSlow ε x 0 b (k - 1))).trans ?_
      rw [linearSlow_sub, sub_zero]
      exact add_le_add (ht.slow y _) (h.slow b _)))

include h ht

theorem source_diff (b : Path (Z × V)) (y z : Pair Z V) :
    Rows ε C (y - z) (h.source ht b y - h.source ht b z) := by
  constructor
  · apply norm_le_of_nonempty.mpr
    intro i
    change ‖S.linearFast ε x y b (i - 1) - S.linearFast ε x z b (i - 1)‖ ≤ _
    rw [linearFast_sub]
    exact ht.fast _ _
  · apply norm_le_of_nonempty.mpr
    intro k
    change ‖S.linearSlow ε x y b (k - 1) - S.linearSlow ε x z b (k - 1)‖ ≤ _
    rw [linearSlow_sub]
    exact ht.slow _ _

variable (U : SolutionOperator S.A) (G : SolutionOperator S.D)

def update (h : S.ForcingBounds ε R x) (ht : S.TangentBounds ε C x)
    (U : SolutionOperator S.A) (G : SolutionOperator S.D)
    (b : Path (Z × V)) (y : Pair Z V) : Pair Z V :=
  (U.op (h.source ht b y).1, G.op (h.source ht b y).2)

theorem update_diff (hU : ‖U.op‖ ≤ K) (hG : ‖G.op‖ ≤ K)
    (b : Path (Z × V)) (y z : Pair Z V) :
    Rows ε (K * C) (y - z) (h.update ht U G b y - h.update ht U G b z) := by
  simpa only [update, Prod.fst_sub, Prod.snd_sub, map_sub, Prod.mk_sub_mk] using
    ResidualBounds.rows_after_inverse U G (h.source_diff ht b y z) hU hG

theorem update_at_zero (hU : ‖U.op‖ ≤ K) (hG : ‖G.op‖ ≤ K)
    (hs : Small ε (K * C)) (b : Path (Z × V)) :
    ‖scale ε (h.update ht U G b 0)‖ ≤ ε⁻¹ * (K * (R * ‖b‖)) := by
  have hk := (norm_nonneg _).trans hU
  have hf : ‖(h.source ht b 0).1‖ ≤ R * ‖b‖ :=
    norm_le_of_nonempty.mpr fun i => h.fast b (i - 1)
  have hg : ‖(h.source ht b 0).2‖ ≤ R * ‖b‖ :=
    norm_le_of_nonempty.mpr fun i => h.slow b (i - 1)
  rw [scale_le_iff hs.pos, mul_inv_cancel_left₀ hs.pos.ne']
  refine ⟨(U.control hU _).trans (mul_le_mul_of_nonneg_left hf hk), ?_⟩
  refine ((G.control hG _).trans (mul_le_mul_of_nonneg_left hg hk)).trans ?_
  rw [le_inv_mul_iff₀ hs.pos]
  exact mul_le_of_le_one_left (mul_nonneg hk ((norm_nonneg _).trans hg)) hs.le_one

theorem tangent_of_fixed {b : Path (Z × V)} {y : Pair Z V}
    (hf : h.update ht U G b y = y) : S.Tangent ε x y b := by
  have hu := U.op_eq_iff.mp (show U.op (h.source ht b y).1 = y.1 from congrArg Prod.fst hf)
  have hg := G.op_eq_iff.mp (show G.op (h.source ht b y).2 = y.2 from congrArg Prod.snd hf)
  exact ⟨fun i => by simpa [source] using hu i, fun k => by simpa [source] using hg k⟩

theorem solve [CompleteSpace Z] [CompleteSpace V]
    (hU : ‖U.op‖ ≤ K) (hG : ‖G.op‖ ≤ K) (hs : Small ε (K * C)) (b : Path (Z × V)) :
    ∃ y, S.Tangent ε x y b ∧ ‖y‖ ≤ 2 * ε⁻¹ * K * R * ‖b‖ := by
  obtain ⟨y, hf, hnorm⟩ := solve_affine (h.update ht U G b)
    (h.update_diff ht U G hU hG b) hs
  refine ⟨y, h.tangent_of_fixed ht U G hf, hnorm.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (h.update_at_zero ht U G hU hG hs b)
    zero_le_two).trans_eq (by ring)

end ForcingBounds

/-- A bound for the full inverse in the original sequence norm. It may depend
on ε as the individual block lengths grow. -/
def inverseCost (ε K C₀ L T : ℝ) : ℝ :=
  gain ε L T * (2 * ε⁻¹ * K * forcingCost ε C₀ L T + 1)

namespace LocalBounds

variable (h : S.LocalBounds ε M C₀ L H T) (U : SolutionOperator S.A)
  (G : SolutionOperator S.D) (hU : ‖U.op‖ ≤ K) (hG : ‖G.op‖ ≤ K)
  (hs : Small ε (K * rowConstant M C₀ L H T)) (hM : 2 * (K * C₀) < M)
  (hx : Box ε M x) (hsol : S.Solves ε x)

include h U G hU hG hs hM hx hsol

/-- The four-dimensional inverse is obtained by solving on retained indices,
then using all intermediate variations. No extra transversality assumption
or asymptotic limit of the coefficients is used in this argument. -/
theorem jacobian_inverse [CompleteSpace Z] [CompleteSpace V] :
    Bilateral.HasInverse (S.jacobian ε x) (fun _ => 1) (inverseCost ε K C₀ L T) := by
  have hi := (h.residuals hs.pos.le hs.le_one).interior U G hU hG hs hM hx hsol
  have ht := h.tangent hs.pos hs.le_one hx hsol hi
  have hf := h.forcing hs.pos hx
  have hg := gain_one hs.pos.le h.first T
  have hg' := zero_le_one.trans hg
  have hc := forcingCost_nonneg hs.pos.le h.constant h.first T
  have he := hs.pos
  have hK := (norm_nonneg _).trans hU
  have hp : 0 ≤ inverseCost ε K C₀ L T := by unfold inverseCost; positivity
  refine ⟨hp, ?_⟩
  intro b B hb
  have hb' : ∀ i, ‖b i‖ ≤ B := by simpa using hb
  let f := ofNormedAddCommGroupDiscrete b B hb'
  have hbf : ‖f‖ ≤ B := norm_le_of_nonempty.mpr hb'
  obtain ⟨y, hy, hnorm⟩ := hf.solve ht U G hU hG hs f
  let w := fun i => (y.1 i, S.through ε x y f i)
  have hw : ∀ i, w (i + 1) = S.jacobian ε x i (w i) + b (i + 1) := hy.full
  have hbound (i : ℤ) : ‖w i‖ ≤ inverseCost ε K C₀ L T * B := by
    have h₁ : ‖y.1 i‖ ≤ gain ε L T * (‖y‖ + ‖f‖) :=
      ((y.1.norm_coe_le_norm i).trans (norm_fst_le y)).trans
        ((le_add_of_nonneg_right (norm_nonneg _)).trans
          (le_mul_of_one_le_left (by positivity) hg))
    refine (norm_prod_le_iff.mpr ⟨h₁, h.through_bound he x y f i⟩).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add hnorm le_rfl) hg').trans ?_
    exact (le_of_eq (by unfold inverseCost; ring :
        gain ε L T * (2 * ε⁻¹ * K * forcingCost ε C₀ L T * ‖f‖ + ‖f‖) =
          inverseCost ε K C₀ L T * ‖f‖)).trans (mul_le_mul_of_nonneg_left hbf hp)
  refine ⟨w, hw, by simpa using hbound, ?_⟩
  rintro z hz ⟨R, hR⟩
  have hz' : ∀ i, ‖z i‖ ≤ R := by simpa using hR
  refine sub_eq_zero.mp (ht.kernel U G hU hG hs (z - w) ?_ ?_)
  · exact ⟨R + inverseCost ε K C₀ L T * B, fun i =>
      (norm_sub_le _ _).trans (add_le_add (hz' i) (hbound i))⟩
  · intro i
    rw [Pi.sub_apply, Pi.sub_apply, hz, hw, map_sub, add_sub_add_right_eq_sub]

/-- Uniform over all bounded right sides for a fixed small positive detuning. -/
theorem full_inverse [CompleteSpace Z] [CompleteSpace V] :
    ∃ N : ℝ, Bilateral.HasInverse
      (fun i => fderiv ℝ (S.hit ε i) (S.point ε x i)) (fun _ => 1) N := by
  have he : (fun i => fderiv ℝ (S.hit ε i) (S.point ε x i)) = S.jacobian ε x :=
    funext fun i => (h.jacobian_spec hx i).fderiv
  rw [he]
  exact ⟨_, h.jacobian_inverse U G hU hG hs hM hx hsol⟩

end LocalBounds
end System
end Kirchhoff.Slow.Matching
