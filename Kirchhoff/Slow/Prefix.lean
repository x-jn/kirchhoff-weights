module

public import Kirchhoff.Slow.MatchingSchedule

@[expose] public section

/-!
# Intermediate returns along a rounded pendulum schedule

The limiting radius is fixed before imposing any cutoff. The proof estimates
each prefix against the exact continuous motion at its last complete word.
An unfinished word contributes at most ninety elementary increments. This
also bounds the perturbed trajectory in the matching box and proves that
the original returns are unchanged by the auxiliary cutoff.
-/

noncomputable section

namespace Kirchhoff.Slow.Estimate

open Set Filter Topology
open Kirchhoff.Itinerary
open Schedule Pendulum Discretize Increments

variable {α K R T ε M γ : ℝ} {x : Point} {m i : ℕ}

/-- Stop a stay at any complete word. The right-hand geometric tail
for the entire stay is dominated by the tail of the shorter prefix. -/
theorem prefix_mesh {B : ℕ → ℕ → Point → Point}
    (he : 0 < ε) (he' : ε ≤ 1) (hM : fieldCost α K R ≤ M)
    (hs : 180 * ε * M ≤ 1) (ht : 0 ≤ T) (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hm : m ≤ 90) (hx : ‖x‖ ≤ R) (hb : WordData α K T γ ε M B m x)
    (hi : i ≤ ⌊T / ε⌋₊) :
    ‖run ε B m i x - flow α K (i * ε) x‖ ≤ meshCost M T γ * ε := by
  let p := fun t => (flow α K t x, (0 : Point))
  have hp (t : ℝ) (_ : t ∈ Icc 0 T) :
      HasDerivAt p (tangent (field α K) (p t)) t := by
    simp only [p, tangent, map_zero]
    exact (flow_derivative α K x t).prodMk (hasDerivAt_const _ _)

  have hd (j : ℕ) (hj : j < i) :
      0 ≤ envelope γ ⌊T / ε⌋₊ j ∧
      envelope γ ⌊T / ε⌋₊ j ≤ γ ^ j + γ ^ (i - 1 - j) := by
    unfold envelope
    exact ⟨add_nonneg (pow_nonneg hγ _) (pow_nonneg hγ _),
      add_le_add le_rfl (pow_le_pow_of_le_one hγ hγ'.le (by omega))⟩
  have h₀ : ‖(p 0).2‖ ≤ 1 := by simp [p]
  have h := mesh_error (B := B) (δ := envelope γ ⌊T / ε⌋₊)
    he.le he' ((fieldCost_nonneg _ _ _).trans hM) hs
    (prefix_time he.le (rounding ht he).1 hi) hγ hγ' hm hd
    (fun j hj => (hb j (hj.trans_le hi)).1)
    ((field_bounds α K R).weaken hM hM) hp h₀
    (fun t _ => (field_speed α K R hx t).trans hM)
    (fun j hj => (hb j (hj.trans_le hi)).2)
  simpa [p, tangent] using (norm_fst_le _).trans h


variable {Z : Type*} [NormedAddCommGroup Z]
  {A : Bool → Point} {W : Bool → Word} {B : ℕ → Z × Point → Point}
  {a n : ℕ} {q : List Stay}

theorem slice_partial (ε : ℝ) (B : ℕ → Z × Point → Point) (a m i j : ℕ) :
    slice ε B a (i * m + j) =
      word ε (Discretize.chunk B a m i) j ∘ run ε (Discretize.chunk B a m) m i := by
  rw [slice_split, slice_run, word_eq_iterate]
  simp only [slice, Nat.add_assoc]
  rfl

/-- A prefix of a stay, including an arbitrary incomplete final word. -/
theorem prefix_single (he : 0 < ε) (he' : ε ≤ 1) (hM : fieldCost α K R ≤ M)
    (hs : 180 * ε * M ≤ 1) (ht : 0 ≤ T) (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hm : 0 < m) (hm' : m ≤ 90) (hx : ‖x‖ ≤ R)
    (hb : WordData α K T γ ε M (Discretize.chunk B a m) m x)
    (hn : n < ⌊T / ε⌋₊ * m) :
    ‖slice ε B a n x - flow α K ((↑(n/m) : ℝ) * ε) x‖ ≤
      (meshCost M T γ + 90 * M) * ε := by
  have hi := (Nat.div_lt_iff_lt_mul hm).mpr hn
  have hj := Nat.mod_lt n hm
  have h := prefix_mesh he he' hM hs ht hγ hγ' hm' hx hb hi.le
  have hj' : (↑(n%m) : ℝ) ≤ 90 := by exact_mod_cast hj.le.trans hm'
  have hM₀ := (fieldCost_nonneg α K R).trans hM
  have heq : slice ε B a n =
      word ε (Discretize.chunk B a m (n/m)) (n%m) ∘
        run ε (Discretize.chunk B a m) m (n/m) := by
    rw [← slice_partial, mul_comm, Nat.div_add_mod]
  rw [heq, Function.comp_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add ((hb _ hi).1.displacement he.le hj.le _) h).trans ?_)
  calc
    _ ≤ ε * (90 * M) + meshCost M T γ * ε := by gcongr
    _ = _ := by ring


/-- The per-word derivative bounds apply at every elementary hit.
The same input bound is valid at a shifted block offset. -/
theorem Checks.arc_lip (hb : Checks A W γ ε M B a q x) (i : ℕ)
    (hi : i < hits W ε q) (u v : Point) :
    ‖B (a+i) (0,u) - B (a+i) (0,v)‖ ≤ M * ‖u-v‖ := by
  obtain ⟨l,t,r,k,j,he,hk,hj,hpos⟩ := split_hit hi
  have h := ((checks_iff.mp hb l t r he) k hk).1.value_lip hj u v
  simpa only [Discretize.chunk, hpos, Nat.add_assoc] using h

/-- Stability from the first hit to any later hit inside the list. -/
theorem prefix_lip (he : 0 < ε) (hM : 0 ≤ M) (hq : Positive q)
    (hb : Checks A W γ ε M B a q x) (hn : n ≤ hits W ε q) (u v : Point) :
    ‖slice ε B a n u - slice ε B a n v‖ ≤
      Real.exp (M * (90 * duration q)) * ‖u-v‖ := by
  let d := fun i => ‖slice ε B a i u - slice ε B a i v‖
  have step (i : ℕ) (hi : i < n) : d (i + 1) ≤ (1 + M * ε) * d i + 0 := by
    let f := slice ε B a i
    change ‖f u + ε • B (a+i) (0,f u) - (f v + ε • B (a+i) (0,f v))‖ ≤ _
    rw [add_sub_add_comm, ← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg he.le]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hb.arc_lip i (hi.trans_le hn) (f u) (f v)) he.le)).trans_eq (by
        change d i + ε * (M * d i) = _
        ring)
  have ht := prefix_time he.le (hits_time W hq he) hn
  have h := gronwall (u := d) (e := fun _ => 0) hM he.le ht (norm_nonneg _)
    (fun _ _ => le_rfl) step
  simpa only [Finset.sum_const_zero, add_zero] using! h


/-- The continuous comparison point at a prefix. A partly traversed
word is compared to its own starting point. -/
def prefixPoint (A : Bool → Point) (W : Bool → Word) (ε : ℝ) :
    List Stay → ℕ → Point → Point
  | [], _, x => x
  | t :: q, n, x =>
    if n < ⌊t.2 / ε⌋₊ * (W t.1).hits
    then flow (A t.1).1 (A t.1).2 ((↑(n / (W t.1).hits) : ℝ) * ε) x
    else prefixPoint A W ε q (n - ⌊t.2 / ε⌋₊ * (W t.1).hits) (move A t x)

/-- Prefix cost for all stops, including stops at the end of a block.
Only the fixed durations and elementary bounds enter this constant. -/
def prefixCost (M γ : ℝ) : List Stay → ℝ
  | [] => 0
  | t :: q => max (meshCost M t.2 γ + 90 * M)
    (Real.exp (M * (90 * duration q)) * stayBound M t.2 γ + prefixCost M γ q)

/-- The reference radius is chosen without knowing the elementary bounds. -/
theorem reference_radius (he : 0 < ε) (hq : Positive q) (hx : ‖x‖ ≤ R)
    (hn : n ≤ hits W ε q) :
    ‖prefixPoint A W ε q n x‖ ≤ endRadius A R q := by
  induction q generalizing R n x with
  | nil => exact hx
  | cons t q ih =>
    have ht := (hq t (List.mem_cons_self ..)).le
    have htail : Positive q := fun s hs => hq s (List.mem_cons_of_mem _ hs)
    rw [prefixPoint, endRadius]
    split
    next h =>
      have hi := (Nat.div_lt_iff_lt_mul (W t.1).hits_pos).mpr h
      have htime := prefix_time he.le (rounding ht he).1 hi.le
      exact (flow_radius _ _ R hx (by positivity)).trans
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_left htime (fieldCost_nonneg _ _ _))).trans
          (le_endRadius A (radius A R t) htail))
    next =>
      rw [hits_cons] at hn
      exact ih htail (flow_radius (A t.1).1 (A t.1).2 R hx ht) (by omega)


/-- Track every prefix against the continuous piecewise flow. -/
theorem prefix_error (he : 0 < ε) (he' : ε ≤ 1) (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hs : 180 * ε * M ≤ 1) (hq : Positive q) (hM : threshold A R q ≤ M)
    (hx : ‖x‖ ≤ R) (hb : Checks A W γ ε M B a q x) (hn : n ≤ hits W ε q) :
    ‖slice ε B a n x - prefixPoint A W ε q n x‖ ≤ prefixCost M γ q * ε := by
  induction q generalizing a n R x with
  | nil =>
    have hn' : n = 0 := Nat.eq_zero_of_le_zero hn
    simp [hn', slice, prefixPoint, prefixCost]
  | cons t q ih =>
    rw [threshold, max_le_iff] at hM
    rw [Checks] at hb
    have ht := (hq t (List.mem_cons_self ..)).le
    have hm : (W t.1).hits ≤ 90 := by cases W t.1 <;> simp
    have htail : Positive q := fun s hs => hq s (List.mem_cons_of_mem _ hs)
    rw [prefixPoint, prefixCost]
    split
    next h =>
      exact (prefix_single he he' hM.1 hs ht hγ hγ' (W t.1).hits_pos
        hm hx hb.1 h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le)
    next h =>
      let m := ⌊t.2 / ε⌋₊ * (W t.1).hits
      have hm' : m ≤ n := le_of_not_gt h
      have hn' : n - m ≤ hits W ε q := by rw [hits_cons] at hn; unfold m; omega
      have hmove : ‖move A t x‖ ≤ radius A R t := flow_radius _ _ _ hx ht
      have hpre := ih htail hM.2 hmove hb.2 hn'
      have hstep := (single he he' hM.1 hs ht hγ hγ' hm hx hb.1).value
      have hlip := prefix_lip he ((fieldCost_nonneg _ _ _).trans hM.1) htail hb.2 hn'
      have heq : slice ε B a n =
          slice ε B (a + m) (n - m) ∘
            run ε (Discretize.chunk B a (W t.1).hits) (W t.1).hits ⌊t.2 / ε⌋₊ := by
        rw [← slice_run, ← slice_split, Nat.add_sub_of_le hm']
      rw [heq, Function.comp_apply]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le)
      apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      rw [add_mul, mul_assoc]
      exact add_le_add
        ((hlip _ (move A t x)).trans (mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le))
        hpre


/-- A direct radius bound for the discrete orbit, including the
last hit of each stay and every offset in a ninety-hit word. -/
theorem prefix_range (he : 0 < ε) (he' : ε ≤ 1) (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hs : 180 * ε * M ≤ 1) (hq : Positive q) (hM : threshold A R q ≤ M)
    (hx : ‖x‖ ≤ R) (hb : Checks A W γ ε M B a q x) (hn : n ≤ hits W ε q) :
    ‖slice ε B a n x‖ ≤ endRadius A R q + prefixCost M γ q * ε :=
  (norm_le_norm_sub_add _ (prefixPoint A W ε q n x)).trans
    ((add_le_add (prefix_error he he' hγ hγ' hs hq hM hx hb hn)
      (reference_radius he hq hx hn)).trans_eq (add_comm _ _))


/-! ## Uniform estimates on the three routes -/

open Matching

namespace Route

variable [NormedSpace ℝ Z] {S : Matching.System Z Point}
  {L β H : ℝ} {p : List Point} {r : Route}

/-- The common radius, independent of the elementary estimates. -/
def referenceBound (α L β H : ℝ) (p : List Point) (R : ℝ) : ℝ :=
  maxThree α L β H p (endRadius (params α L β H) R)

/-- The one coefficient for all intermediate errors on all three
itineraries. -/
def prefixBound (α L β H : ℝ) (p : List Point) (M γ : ℝ) : ℝ :=
  maxThree α L β H p (prefixCost M γ)

/-- A prefix estimate with constants independent of the block index
and of the detuning. Only the elementary data at the limiting points
are needed. -/
theorem Aligned.prefix_range (ha : Aligned r W α L β H p ε S)
    (hα : 0 < α) (hL : 0 < L) (hβ : 0 < β) (hH : 0 < H)
    (hp : ∀ t ∈ p, 0 < t.1 ∧ 0 < t.2)
    (he : 0 < ε) (he' : ε ≤ 1) (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hs : 180 * ε * M ≤ 1)
    (hM : maxThree α L β H p (threshold (params α L β H) R) ≤ M)
    (hR : ∀ k, ‖mark α L β H p r k‖ ≤ R)
    (hb : ∀ k, Checks (params α L β H) W γ ε M (S.pull k) 0
      (script α L β H p r k) (mark α L β H p r k))
    (k : ℤ) (hn : n ≤ S.blocks.length k) :
    ‖S.visit ε 0 k n‖ ≤ referenceBound α L β H p R + prefixBound α L β H p M γ * ε := by
  have hq : Positive (script α L β H p r k) := by
    obtain ⟨j,hj⟩ := script_eq α L β H p r k
    rw [hj]
    exact positive_stays hα hL hβ hH hp j
  rw [ha.length k] at hn
  have h := Estimate.prefix_range he he' hγ hγ' hs hq
    ((le_maxThree _ _ _ _ _ _ r k).trans hM) (hR k) (hb k) hn
  rw [slice_origin] at h
  simp only [Matching.System.visit, Matching.System.advance, Prod.fst_zero, Prod.snd_zero,
    FunLike.coe_zero, Pi.zero_apply, add_zero, ha.point]
  exact h.trans (add_le_add (le_maxThree _ _ _ _ _ _ r k)
    (mul_le_mul_of_nonneg_right (le_maxThree _ _ _ _ _ _ r k) he.le))


/-- The actual orbit in the matching box. The constant multiplying ε
may depend on the chosen cutoff, but the leading radius does not. -/
theorem Aligned.inside {m C D J : ℝ} (ha : Aligned r W α L β H p ε S)
    (hα : 0 < α) (hL : 0 < L) (hβ : 0 < β) (hH : 0 < H)
    (hp : ∀ t ∈ p, 0 < t.1 ∧ 0 < t.2)
    (he : 0 < ε) (he' : ε ≤ 1) (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hs : 180 * ε * M ≤ 1)
    (hM : maxThree α L β H p (threshold (params α L β H) R) ≤ M)
    (hR : ∀ k, ‖mark α L β H p r k‖ ≤ R)
    (hb : ∀ k, Checks (params α L β H) W γ ε M (S.pull k) 0
      (script α L β H p r k) (mark α L β H p r k))
    (hl : S.LocalBounds ε m C D J T) {y : Pair Z Point} (hy : Box ε m y) (i : ℤ) :
    ‖S.slowAt ε y i‖ ≤ referenceBound α L β H p R +
      (prefixBound α L β H p M γ + 2 * m * Real.exp (D * T)) * ε := by
  have href : ‖S.slowAt ε 0 i‖ ≤ referenceBound α L β H p R +
      prefixBound α L β H p M γ * ε :=
    ha.prefix_range hα hL hβ hH hp he he' hγ hγ' hs hM hR hb _ (S.blocks.offset_lt i).le
  exact (norm_le_norm_sub_add _ (S.slowAt ε 0 i)).trans
    ((add_le_add (hl.displacement he.le he' hy i) href).trans_eq (by ring))


/-- Choose the inner cutoff radius U first. Enlarging the derivative
bounds, the box constant or the time bound afterwards only affects
how small a detuning is needed. -/
theorem inside_eventually {U : ℝ} (hc : referenceBound α L β H p R < U)
    (γ M m D T : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, referenceBound α L β H p R +
      (prefixBound α L β H p M γ + 2 * m * Real.exp (D * T)) * ε < U := by
  let b := prefixBound α L β H p M γ + 2 * m * Real.exp (D * T)
  have h : Continuous (fun t => referenceBound α L β H p R + b * t) := by fun_prop
  exact h.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hc))

/-- Uniform removal of the slow cutoff throughout the matching box. -/
theorem Aligned.uncut {m C D J U : ℝ} (ha : Aligned r W α L β H p ε S)
    (hα : 0 < α) (hL : 0 < L) (hβ : 0 < β) (hH : 0 < H)
    (hp : ∀ t ∈ p, 0 < t.1 ∧ 0 < t.2)
    (he : 0 < ε) (he' : ε ≤ 1) (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hs : 180 * ε * M ≤ 1)
    (hM : maxThree α L β H p (threshold (params α L β H) R) ≤ M)
    (hR : ∀ k, ‖mark α L β H p r k‖ ≤ R)
    (hb : ∀ k, Checks (params α L β H) W γ ε M (S.pull k) 0
      (script α L β H p r k) (mark α L β H p r k))
    (hl : S.LocalBounds ε m C D J T)
    (hc : referenceBound α L β H p R +
      (prefixBound α L β H p M γ + 2 * m * Real.exp (D * T)) * ε < U)
    {y : Pair Z Point} (hy : Box ε m y) (i : ℤ) :
    ‖S.slowAt ε y i‖ < U :=
  (ha.inside hα hL hβ hH hp he he' hγ hγ' hs hM hR hb hl hy i).trans_lt hc

end Route
end Kirchhoff.Slow.Estimate
