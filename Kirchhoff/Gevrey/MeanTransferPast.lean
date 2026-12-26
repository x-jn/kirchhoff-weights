module

public import Kirchhoff.Gevrey.MeanTransferRaw

@[expose] public section

/-!
# The high-frequency past for near-analytic waits

The corrected action and its jump theorem are those of Jianuo Xu,
Kirchhoff/Cascade/Far.lean, revision 4b330a2d82b80b1d2d35148af923ff28271aed96
(CC BY 4.0). There is a fixed cost per generation for arbitrary truncations
and joins. The geometric cost has constants chosen before the periodic data and the length of the wait window.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MeanTransfer.Past

open Real Set Finset Filter Averaging Cascade Trial
open Gluing (Pair)
open scoped Topology

variable {V δ M a : ℝ} {X : Shift} {J P Q : ℝ} {l K W j j₀ n : ℕ}

theorem profile_mul (hx : 0 < X.x) (i k : ℕ) :
    FarSum.profile X i * FarSum.profile X k ≤ FarSum.profile X (i+k) :=
  FarSum.profile_mul hx i k

theorem clock_past_le (ha : 1 < a) (hx : 0 < X.x)
    (hj : FarSum.profileFactor a X ≤ J) (hjl : j ≤ l) :
    Path.H a J X j ≤ 2 * FarSum.profileFactor a X * Path.H a J X l := by
  have hw := FarSum.profile_weight ha hx
  have ht := FarSum.profile_clock ha hx hj
  have hb := hw.B_pos
  have hp := hw.a_pos
  have hz := hw.positive j
  apply (ht.upper j).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (ht.lower l) (by positivity :
    0 ≤ 2 * FarSum.profileFactor a X))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hjl
  calc
    _ ≤ 2 * J^2 * a^j * FarSum.profile X j *
        (FarSum.profileFactor a X * (a^k * FarSum.profile X k)) :=
      le_mul_of_one_le_right (by positivity) (hw.ge_one k)
    _ = 2 * FarSum.profileFactor a X *
        (J^2 * a^(j+k) * (FarSum.profile X j * FarSum.profile X k)) := by
      rw [pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (profile_mul hx j k) (by positivity)) (by positivity)

theorem past_geometric (ha : 1 < a) (h : j₀+n < l-K) :
    (∑ i ∈ range (n+1), (a⁻¹)^(l-(j₀+i))) ≤ FarSum.geometric a * (a⁻¹)^K := by
  let f := fun i => l-(j₀+i)
  have hi : Set.InjOn f (Finset.range (n+1) : Set ℕ) := by
    intro i hi k hk he
    have hi' := mem_range.mp (show i ∈ range (n+1) from hi)
    have hk' := mem_range.mp (show k ∈ range (n+1) from hk)
    unfold f at he
    omega
  have hx : ∀ j ∈ (range (n+1)).image f, 0 + K ≤ j := by
    intro j hj
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hj
    have := mem_range.mp hi'
    unfold f
    omega
  have hh := FarSum.shifted_geometric_sum ha hx
  rw [sum_image hi] at hh
  simpa only [f,Nat.sub_zero] using hh

def base (M V : ℝ) := 2*M + M^4 * V

def fast (M a P Q : ℝ) := Far.Motion.fastFactor M M * Path.factor a * Frequencies.scaleBound P Q

def tail (M a : ℝ) (X : Shift) (P Q : ℝ) :=
  fast M a P Q * (2 * FarSum.profileFactor a X) * FarSum.geometric a

def cost (M V a : ℝ) (X : Shift) (P Q J : ℝ) (l j : ℕ) :=
  base M V + fast M a P Q * (Path.H a J X j * (a⁻¹)^(l-j))

theorem base_nonneg (hm : 0 < M) (hV : 0 ≤ V) : 0 ≤ base M V := by
  unfold base
  positivity

theorem fast_pos (hm : 0 < M) (ha : 1 < a) (hP : 0 < P) (Q : ℝ) :
    0 < fast M a P Q := by
  have hf := zero_lt_one.trans_le (Path.factor_ge_one ha)
  have hg := Frequencies.scaleBound_pos hP Q
  unfold fast Far.Motion.fastFactor
  positivity

theorem sum_cost (hm : 0 < M) (ha : 1 < a) (hx : 0 < X.x) (hP : 0 < P) (hV : 0 ≤ V)
    (hj : FarSum.profileFactor a X ≤ J) (h : j₀+n < l-K) :
    (∑ i ∈ range (n+1), cost M V a X P Q J l (j₀+i)) ≤
      base M V * l + tail M a X P Q * (a⁻¹)^K * Path.H a J X l := by
  have hw := FarSum.profile_weight ha hx
  have ht := FarSum.profile_clock ha hx hj
  have hb := hw.B_pos
  have hp := hw.a_pos
  have hh : 0 < Path.H a J X l := ht.positive hw l
  have hf := fast_pos hm ha hP Q
  unfold cost
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_comm _ (base M V)]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (by omega : n+1 ≤ l)) (base_nonneg hm hV)) ?_
  calc
    _ ≤ ∑ i ∈ range (n+1), fast M a P Q *
        (2 * FarSum.profileFactor a X * Path.H a J X l * (a⁻¹)^(l-(j₀+i))) := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (clock_past_le ha hx hj (by omega : j₀+i ≤ l)) (by positivity)) hf.le
    _ ≤ fast M a P Q * (2 * FarSum.profileFactor a X * Path.H a J X l *
          (FarSum.geometric a * (a⁻¹)^K)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (past_geometric ha h) (by positivity)) hf.le
    _ = _ := by unfold tail; ring

structure Budget (M V a : ℝ) (X : Shift) (P Q δ J : ℝ) (K W : ℕ) : Prop where
  growth : 1 < a
  shift : 0 < X.x
  lower : 0 < P
  allowance : 0 < δ
  positive : 0 < M
  modulus : 0 ≤ V
  factor : FarSum.profileFactor a X ≤ J
  window : W * FarSum.profileFactor a X ≤ J
  high : 2*M^4 * Frequencies.scaleBound P Q * (a⁻¹)^K ≤ 1
  low : tail M a X P Q * (a⁻¹)^K ≤ δ/4
  fixed : base M V ≤ δ/4 * J * (√a-1)

theorem Budget.sum (hb : Budget M V a X P Q δ J K W) (h : j₀+n < l-K) :
    (∑ i ∈ range (n+1), cost M V a X P Q J l (j₀+i)) ≤ δ/2 * Path.H a J X l := by
  have hδ := hb.allowance
  have ht := FarSum.profile_clock hb.growth hb.shift hb.factor
  have hh : 0 < Path.H a J X l := ht.positive (FarSum.profile_weight hb.growth hb.shift) l
  have hj := ht.J_pos
  apply (sum_cost hb.positive hb.growth hb.shift hb.lower hb.modulus hb.factor h).trans
  have h₁ := mul_le_mul_of_nonneg_right hb.fixed (by positivity : 0 ≤ (l : ℝ))
  have h₂ := mul_le_mul_of_nonneg_left (Raw.clock_lower hb.growth hb.shift hb.factor l)
    (show 0 ≤ δ/4 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hb.low hh.le
  linarith only [h₁,h₂,h₃,mul_pos hδ hj]

theorem eventual_budget (ha : 1 < a) (hx : 0 < X.x) (hm : 0 < M) (hP : 0 < P) (Q : ℝ)
    (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ W : ℕ, ∀ V ≥ (0:ℝ), ∀ᶠ J : ℕ in atTop, Budget M V a X P Q δ J K W := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr (zero_lt_one.trans ha)).le
    (inv_lt_one_of_one_lt₀ ha)
  have hzero (r : ℝ) : Tendsto (fun K : ℕ => r * (a⁻¹)^K) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul r
  filter_upwards [(hzero (2*M^4 * Frequencies.scaleBound P Q)).eventually_le_const zero_lt_one,
    (hzero (tail M a X P Q)).eventually_le_const (show 0 < δ/4 by positivity)] with K h₀ h₁
  intro W V hV
  have hg : 1 < √a := by simpa using Real.sqrt_lt_sqrt zero_le_one ha
  have hj : Tendsto (fun J : ℕ => δ/4 * (J : ℝ) * (√a-1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity :
      0 < δ/4)).atTop_mul_const (sub_pos.mpr hg)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (FarSum.profileFactor a X)), Raw.eventual_factor a X W,
    hj.eventually (eventually_ge_atTop (base M V))] with J h₂ h₃ h₄
  exact ⟨ha,hx,hP,hδ,hm,hV,h₂,h₃,h₀,h₁,h₄⟩

variable {N S first stop : ℕ} {w : ℕ → ℕ} {μ β E L D b : ℝ} {Ω : Label → ℝ}
  {U : ℕ → Far.Arc (Mode N)} {i : Mode N} {y : ℕ → Pair}

/-- A subchain of a single generation. -/
theorem Budget.block (h : Budget M V a X P Q δ J K W)
    (hμ : 0 < μ) (hm : Far.Arc.control μ β E L ≤ M) (hd : D ≤ M)
    (hw : ∀ m ≤ 4*N, w m ≤ Path.wait a J X (m/4) + W)
    (had : Frequencies.Admissible S Ω) (hs : Far.Scaled S Ω a w U)
    (hl : P * a^i.val.1 ≤ Ω i.val) (hu : Ω i.val ≤ Q * a^i.val.1)
    (hv : ∀ k < Path.cut w N, Far.Arc.Valid μ β E L D b (U k))
    (hc : Raw.Cap N w (Raw.jump U b) V)
    (hy : ∀ k < Path.cut w N, y (k+1) = (U k).action b i (y k))
    (hpiece : Path.Piece N w j first n) (hj : j < i.val.1-K) :
    Far.Distortion (cost M V a X P Q J i.val.1 j)
      (√(pairSq (y first))) (√(pairSq (y (first+n+1)))) := by
  let F := Far.along U b i y first
  have ha := h.growth
  have ha' := zero_lt_one.trans ha
  have hM := h.positive
  have hz := Frequencies.scaleBound_pos h.lower Q
  have hchain : Far.Motion.Chain M F n :=
    Raw.along_controlled hμ hm (fun k hk => hv _ (hpiece.valid hk))
      (fun k hk => hy _ (hpiece.valid hk))
  have ht' : ∀ k ≤ n, (F k).T ≤ M :=
    fun k hk => (hv _ (hpiece.valid hk)).upper.trans hd
  have hpast : Far.Past a (Frequencies.scaleBound P Q) i.val.1 K F n (fun _ => j) := by
    intro k hk
    refine ⟨hj,?_⟩
    change ((U (first+k)).ρ i)⁻¹ ≤ _
    rw [hs.at_step (hpiece.valid hk), hpiece.generation_eq hk]
    exact had.past_bound ha' h.lower hl hu (by omega)
  have hh := hchain.high (hpast.high ha hz hchain h.high)
  have hjump : Far.Motion.totalJump F n ≤ V := hc.jumps hpiece i y
  have hcount : (↑(n+1):ℝ) ≤ Path.factor a * Path.H a J X j :=
    (Nat.cast_le.mpr hpiece.count_le).trans
      (Path.count_bound ha h.shift h.factor h.window hw hpiece.generation)
  have hsum : (∑ k ∈ range (n+1), (F k).ρ⁻¹) ≤
      Path.factor a * Path.H a J X j * (Frequencies.scaleBound P Q * (a⁻¹)^(i.val.1-j)) := by
    apply (sum_le_sum (s := range (n+1)) (fun k hk =>
      (hpast k (Nat.le_of_lt_succ (mem_range.mp hk))).2)).trans
    rw [sum_const, card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcount (by positivity)
  have he : 2*M + Far.Motion.highCost M F n / 2 ≤ cost M V a X P Q J i.val.1 j := by
    have hf : 0 ≤ Far.Motion.fastFactor M M := by unfold Far.Motion.fastFactor; positivity
    apply (hchain.high_cost_le ht').trans
    apply (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hf))
      (mul_le_mul_of_nonneg_left hjump (by positivity : 0 ≤ M^4))).trans
    exact le_of_eq (by unfold cost fast base; ring)
  have hfinal := hh.mono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) he
  have h₀ : (F 0).S 0 = pairSq (y first) := along_start U b i y first
  have h₁ : (F n).S (F n).T = pairSq (y (first+n+1)) :=
    along_finish (hy _ (hpiece.valid le_rfl))
  rw [Far.Motion.lengthAt, Far.Motion.lengthAt,h₀,h₁] at hfinal
  exact hfinal

theorem squared_le {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : √x ≤ Real.exp (r/2) * √y) : x ≤ Real.exp r * y := by
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rwa [Real.sq_sqrt hx, mul_pow, Real.sq_sqrt hy, sq (Real.exp _), ← Real.exp_add,
    add_halves] at hh

/-- All joins are charged either inside their generation or by converting
the endpoint action to the Euclidean norm at a generation boundary. -/
theorem Budget.transfer (h : Budget M V a X P Q δ J K W)
    (hμ : 0 < μ) (hm : Far.Arc.control μ β E L ≤ M) (hd : D ≤ M)
    (hw : ∀ m ≤ 4*N, w m ≤ Path.wait a J X (m/4) + W)
    (had : Frequencies.Admissible S Ω) (hs : Far.Scaled S Ω a w U)
    (hl : P * a^i.val.1 ≤ Ω i.val) (hu : Ω i.val ≤ Q * a^i.val.1)
    (hv : ∀ k < Path.cut w N, Far.Arc.Valid μ β E L D b (U k))
    (hc : Raw.Cap N w (Raw.jump U b) V)
    (hy : ∀ k < Path.cut w N, y (k+1) = (U k).action b i (y k))
    (hle : first ≤ stop)
    (hstop : stop ≤ Path.cut w (i.val.1-K)) :
    Distortion (δ * Path.H a J X i.val.1) (pairSq (y first)) (pairSq (y stop)) := by
  rcases hle.eq_or_lt with heq | hne
  · subst stop
    have hp := (FarSum.profile_clock h.growth h.shift h.factor).positive
      (FarSum.profile_weight h.growth h.shift) i.val.1
    exact (Distortion.refl _).mono (sizeSq_nonneg _ _) (sizeSq_nonneg _ _)
      (mul_nonneg h.allowance.le hp.le)
  have hi := mem_allLabels.mp i.property
  have hfin : stop ≤ Path.cut w N :=
    hstop.trans ((Path.cut_strictMono w).monotone (by omega))
  obtain ⟨j₀,n,hrun⟩ := Path.split_run hne hfin
  have hp := (Path.cut_strictMono w).lt_iff_lt.mp (hrun.finish.trans_le hstop)
  let t := Path.beginAt w first j₀
  let u := Path.lastIndex w first stop j₀
  let B := fun k => cost M V a X P Q J i.val.1 (j₀+k)
  let Z := fun k => √(pairSq (y k))
  have hblock : ∀ k ≤ n, Far.Distortion (B k) (Z (t k)) (Z (t k + u k + 1)) :=
    fun k hk => h.block hμ hm hd hw had hs hl hu hv hc hy
      (hrun.piece hk) (by omega)
  have hjoin : ∀ k < n, Far.Distortion 0 (Z (t k + u k + 1)) (Z (t (k+1))) := by
    intro k hk
    unfold t u
    rw [hrun.link hk]
    exact Far.Distortion.refl _
  have hh := Far.Distortion.chain (w := fun _ => 0) hblock hjoin
  unfold t u at hh
  rw [sum_const_zero, add_zero, hrun.block_eq le_rfl, hrun.start_eq, hrun.finish_eq] at hh
  have hb := hh.mono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (h.sum hp)
  rw [div_mul_eq_mul_div] at hb
  exact ⟨squared_le (sizeSq_nonneg _ _) (sizeSq_nonneg _ _) hb.forward,
    squared_le (sizeSq_nonneg _ _) (sizeSq_nonneg _ _) hb.backward⟩

end Kirchhoff.Gevrey.MeanTransfer.Past

#print axioms Kirchhoff.Gevrey.MeanTransfer.Past.clock_past_le
#print axioms Kirchhoff.Gevrey.MeanTransfer.Past.Budget.sum
#print axioms Kirchhoff.Gevrey.MeanTransfer.Past.eventual_budget
#print axioms Kirchhoff.Gevrey.MeanTransfer.Past.Budget.block
#print axioms Kirchhoff.Gevrey.MeanTransfer.Past.Budget.transfer
