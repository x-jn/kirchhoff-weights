module

public import Kirchhoff.Gevrey.MeanTransferArc

@[expose] public section

/-!
# Chronological blocks on the four-edge finite trial schedule

This file verifies the eight half-stay tags, the multiplicity of each
return depth, the frequency caps and the decomposition at generation
boundaries. Each subpath may begin or end at an arbitrary outgoing step.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MeanTransfer.Path

open Real Set Finset Averaging Cascade Trial

variable {N j k m first n : ℕ} {w : ℕ → ℕ}

def cut (w : ℕ → ℕ) (j : ℕ) := offset w (4*j)

def count (w : ℕ → ℕ) (j : ℕ) := cut w (j+1) - cut w j

theorem cut_strictMono (w : ℕ → ℕ) : StrictMono (cut w) :=
  fun _ _ h => offset_strictMono w (by omega)

theorem count_pos (w : ℕ → ℕ) (j : ℕ) : 0 < count w j :=
  Nat.sub_pos_of_lt (cut_strictMono w (Nat.lt_succ_self j))

theorem cut_add_count (w : ℕ → ℕ) (j : ℕ) : cut w j + count w j = cut w (j+1) :=
  Nat.add_sub_of_le (cut_strictMono w (Nat.lt_succ_self j)).le

theorem count_eq (w : ℕ → ℕ) (j : ℕ) :
    count w j = ∑ r ∈ range 4, length w (4*j+r) := by
  unfold count cut offset
  rw [Nat.mul_succ, sum_range_add, Nat.add_sub_cancel_left]

/-- A nonempty piece runs over steps first through first+n, inclusive. -/
structure Piece (N : ℕ) (w : ℕ → ℕ) (j first n : ℕ) : Prop where
  generation : j < N
  left : cut w j ≤ first
  right : first + n < cut w (j+1)

def side (w : ℕ → ℕ) (e k : ℕ) := if k ≤ w e then 0 else 1

def depthAt (w : ℕ → ℕ) (e k : ℕ) :=
  if k ≤ w e then w e - k else k - (w e + 1)

/-- The central step has depth zero in the initial half. The first
return after the flight has depth zero in the final half. -/
def layout (N : ℕ) (w : ℕ → ℕ) (j first : ℕ) : Layout where
  tag k := 2 * (pathEdge N w first k - 4*j) +
    side w (pathEdge N w first k) (pathIndex N w first k)
  depth k := depthAt w (pathEdge N w first k) (pathIndex N w first k)

theorem layout_shift (N : ℕ) (w : ℕ → ℕ) (j first k : ℕ) :
    (layout N w j first).shift k = layout N w j (first+k) := by
  simp only [layout, Layout.shift, pathEdge, pathIndex, Nat.add_assoc]

theorem step_depth {s t : Node N w} (h : Step s t) (hfirst : first + k = stamp s) :
    (layout N w j first).depth k = depth s := by
  simp only [layout, pathEdge, pathIndex, hfirst, h.outgoing_eq, depthAt, depth]

namespace Piece

theorem full (w : ℕ → ℕ) (hj : j < N) :
    Piece N w j (cut w j) (count w j - 1) := by
  refine ⟨hj, le_rfl, ?_⟩
  have := cut_add_count w j
  have := count_pos w j
  omega

theorem count_le (h : Piece N w j first n) : n + 1 ≤ count w j := by
  have := h.left
  have := h.right
  unfold count
  omega

theorem valid (h : Piece N w j first n) (hk : k ≤ n) :
    first + k < offset w (4*N) :=
  lt_of_lt_of_le (lt_of_le_of_lt (Nat.add_le_add_left hk first) h.right)
    ((cut_strictMono w).monotone h.generation)

theorem bounds (h : Piece N w j first n) (hk : k ≤ n) :
    4*j ≤ pathEdge N w first k ∧ pathEdge N w first k < 4*(j+1) := by
  have hl := h.left
  have hr := h.right
  unfold cut at hl hr
  obtain ⟨_, hi, he⟩ := path_spec (h.valid hk)
  have hu : offset w (4*j) < offset w (pathEdge N w first k + 1) := by
    rw [offset_succ]
    omega
  have hv : offset w (pathEdge N w first k) < offset w (4*(j+1)) := by omega
  exact ⟨Nat.le_of_lt_succ ((offset_strictMono w).lt_iff_lt.mp hu),
    (offset_strictMono w).lt_iff_lt.mp hv⟩

theorem generation_eq (h : Piece N w j first n) (hk : k ≤ n) :
    pathEdge N w first k / 4 = j := by
  obtain ⟨hl,hr⟩ := h.bounds hk
  omega

theorem ordered (h : Piece N w j first n) (hk : k < n) :
    pathEdge N w first k ≤ pathEdge N w first (k+1) := by
  obtain ⟨_, hi, he⟩ := path_spec (h.valid hk.le)
  obtain ⟨_, hi', he'⟩ := path_spec (h.valid (k := k+1) hk)
  by_contra! hr
  have hl := (offset_strictMono w).monotone (show
    pathEdge N w first (k+1) + 1 ≤ pathEdge N w first k from hr)
  rw [offset_succ] at hl
  omega

theorem tags (h : Piece N w j first n) (hm : 8 ≤ m) :
    (layout N w j first).Valid m n := by
  constructor
  · intro k hk
    obtain ⟨hl, hr⟩ := h.bounds hk
    simp only [layout, side]
    split <;> omega
  · intro k hk
    have ho := h.ordered hk
    obtain ⟨h₁,h₂⟩ := h.bounds hk.le
    obtain ⟨h₃,h₄⟩ := h.bounds (k := k+1) hk
    simp only [layout, side]
    rcases ho.eq_or_lt with he | he
    · obtain ⟨_, _, hj⟩ := path_spec (h.valid hk.le)
      obtain ⟨_, _, hj'⟩ := path_spec (h.valid (k := k+1) hk)
      rw [he] at hj ⊢
      split <;> split <;> omega
    · split <;> split <;> omega
  · intro k hk k' hk' he hd
    obtain ⟨h₁,h₂⟩ := h.bounds hk
    obtain ⟨h₃,h₄⟩ := h.bounds hk'
    simp only [layout, side] at he
    have heq : pathEdge N w first k = pathEdge N w first k' := by
      split at he <;> split at he <;> omega
    obtain ⟨_, _, hj⟩ := path_spec (h.valid hk)
    obtain ⟨_, _, hj'⟩ := path_spec (h.valid hk')
    simp only [layout, depthAt] at hd
    rw [heq] at he hd hj
    by_cases hu : pathIndex N w first k ≤ w (pathEdge N w first k') <;>
      by_cases hv : pathIndex N w first k' ≤ w (pathEdge N w first k') <;>
      simp only [hu,hv,ite_true,ite_false] at hd he <;> omega

theorem restrict_guide {ι : Type*} [Fintype ι] {U : ℕ → Far.Arc ι} {p : Parameters}
    {g : Guide} {b : ℝ} (h : Piece N w j first n)
    (hr : Follows p (layout N w j (cut w j)) g
      (fun k => segment (U (cut w j+k)) b) (count w j-1)) :
    Follows p (layout N w j first) (g.shift (first - cut w j))
      (fun k => segment (U (first+k)) b) n := by
  have hl := h.left
  have hu := h.right
  have he := cut_add_count w j
  have hs := hr.subchain (k := first - cut w j) (t := n) (by omega)
  rw [layout_shift, Nat.add_sub_of_le hl] at hs
  simpa only [← Nat.add_assoc, Nat.add_sub_of_le hl] using hs

theorem freq_le {a P Q : ℝ} {R : ℕ} {Ω : Label → ℝ} {A : ℕ → Far.Arc (Mode N)}
    (h : Piece N w j first n) (ha : 0 < a)
    (had : Frequencies.Admissible R Ω) (hs : Far.Scaled R Ω a w A)
    (i : Mode N) (hl : P * a^i.val.1 ≤ Ω i.val) (hu : Ω i.val ≤ Q * a^i.val.1)
    (hj : i.val.1 ≤ j) (hk : k ≤ n) :
    (A (first+k)).ρ i ≤ FarSum.freq a (Frequencies.scaleBound P Q) i.val.1 j := by
  rw [hs.at_step (h.valid hk), h.generation_eq hk]
  exact had.future_bound ha hl hu hj

end Piece

/-- Locate an arbitrary outgoing step, including a step leaving a shared
middle, in a unique generation interval. -/
theorem locate {t : ℕ} (h : t < cut w N) :
    ∃ j < N, cut w j ≤ t ∧ t < cut w (j+1) := by
  obtain ⟨s,u,hs,ht⟩ := step_at (w := w) (N := N) h
  have hh := edge_lt s
  refine ⟨edge s / 4, by omega, ?_, ?_⟩
  · apply le_trans (show offset w (4 * (edge s / 4)) ≤ offset w (edge s)
      from (offset_strictMono w).monotone (by omega))
    rw [← ht]
    exact (stamp_range s).1
  · apply lt_of_lt_of_le _ (show offset w (edge s + 1) ≤ offset w (4*(edge s/4+1))
      from (offset_strictMono w).monotone (by omega))
    have hu := index_le u
    rw [hs.2, ← hs.1] at hu
    rw [← ht, stamp, offset_succ]
    omega

/-- A nonempty chronological path [first,stop) meeting rounds+1 generations. -/
structure Run (N : ℕ) (w : ℕ → ℕ) (first stop j₀ rounds : ℕ) : Prop where
  nonempty : first < stop
  start : cut w j₀ ≤ first
  start_lt : first < cut w (j₀+1)
  finish : cut w (j₀+rounds) < stop
  finish_le : stop ≤ cut w (j₀+rounds+1)
  retained : j₀ + rounds < N

variable {j₀ rounds stop : ℕ}

theorem split_run (hne : first < stop) (hend : stop ≤ cut w N) :
    ∃ j₀ rounds, Run N w first stop j₀ rounds := by
  obtain ⟨j₀, _, ha, hb⟩ := locate (hne.trans_le hend)
  obtain ⟨j, hj, hc, hd⟩ := locate (show stop-1 < cut w N by omega)
  have hj₀ : j₀ ≤ j := by
    have hx : cut w j₀ < cut w (j+1) := by omega
    exact Nat.le_of_lt_succ ((cut_strictMono w).lt_iff_lt.mp hx)
  refine ⟨j₀, j - j₀, hne, ha, hb, ?_, ?_, ?_⟩
  all_goals (rw [Nat.add_sub_of_le hj₀]; omega)

def beginAt (w : ℕ → ℕ) (first j₀ r : ℕ) := max first (cut w (j₀+r))
def endAt (w : ℕ → ℕ) (stop j₀ r : ℕ) := min stop (cut w (j₀+r+1))
def lastIndex (w : ℕ → ℕ) (first stop j₀ r : ℕ) :=
  endAt w stop j₀ r - beginAt w first j₀ r - 1

namespace Run

theorem start_eq (h : Run N w first stop j₀ rounds) : beginAt w first j₀ 0 = first :=
  max_eq_left h.start

theorem finish_eq (h : Run N w first stop j₀ rounds) : endAt w stop j₀ rounds = stop :=
  min_eq_left h.finish_le

theorem nonempty_block (h : Run N w first stop j₀ rounds) {r : ℕ} (hr : r ≤ rounds) :
    beginAt w first j₀ r < endAt w stop j₀ r := by
  have lo := (cut_strictMono w).monotone (show j₀ + 1 ≤ j₀ + r + 1 by omega)
  have hi := (cut_strictMono w).monotone (Nat.add_le_add_left hr j₀)
  have mid := cut_strictMono w (show j₀+r < j₀+r+1 by omega)
  have := h.start_lt
  have := h.finish
  have := h.nonempty
  unfold beginAt endAt
  omega

theorem block_eq (h : Run N w first stop j₀ rounds) {r : ℕ} (hr : r ≤ rounds) :
    beginAt w first j₀ r + lastIndex w first stop j₀ r + 1 = endAt w stop j₀ r := by
  have := h.nonempty_block hr
  unfold lastIndex
  omega

theorem link (h : Run N w first stop j₀ rounds) {r : ℕ} (hr : r < rounds) :
    beginAt w first j₀ (r+1) = beginAt w first j₀ r + lastIndex w first stop j₀ r + 1 := by
  have hlo := (cut_strictMono w).monotone (show j₀ + 1 ≤ j₀ + r + 1 by omega)
  have hhi := (cut_strictMono w).monotone (show j₀ + r + 1 ≤ j₀ + rounds by omega)
  rw [h.block_eq hr.le, beginAt, endAt, ← Nat.add_assoc]
  have := h.start_lt
  have := h.finish
  omega

theorem piece (h : Run N w first stop j₀ rounds) {r : ℕ} (hr : r ≤ rounds) :
    Piece N w (j₀+r) (beginAt w first j₀ r) (lastIndex w first stop j₀ r) := by
  have hj := h.retained
  refine ⟨by omega, le_max_right .., ?_⟩
  have he := h.block_eq hr
  unfold endAt at he
  omega

theorem far (h : Run N w first stop j₀ rounds) {l K : ℕ}
    (hf : cut w (min N (l+K+1)) ≤ first) : l+K < j₀ := by
  have h₁ := (cut_strictMono w).lt_iff_lt.mp (lt_of_le_of_lt hf h.start_lt)
  have h₂ := h.retained
  omega

end Run


/-- Natural and real versions of the same minimum wait. -/
def wait (a J : ℝ) (X : Shift) (j : ℕ) := ⌈J^2 * a^j * FarSum.profile X j⌉₊

abbrev H (a J : ℝ) (X : Shift) := FarSum.ceilClock a J (FarSum.profile X)

def factor (a : ℝ) := 4 * (3 + 4*a)

variable {a J : ℝ} {X : Shift} {W : ℕ}

theorem factor_ge_one (ha : 1 < a) : 1 ≤ factor a := by unfold factor; linarith

theorem H_succ (ha : 1 < a) (hx : 0 < X.x) (hj : FarSum.profileFactor a X ≤ J)
    (j : ℕ) : H a J X (j+1) ≤ 2*a * H a J X j := by
  have ht := FarSum.profile_clock ha hx hj
  have hw := FarSum.profile_weight ha hx
  have hap := hw.a_pos
  apply (ht.upper _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (ht.lower j) (by positivity : 0 ≤ 2*a))
  rw [pow_succ]
  apply le_trans (mul_le_mul_of_nonneg_left (hw.decreasing (Nat.le_succ j))
    (by positivity : 0 ≤ 2 * J^2 * (a^j * a)))
  exact le_of_eq (by ring)

theorem H_bound (ha : 1 < a) (hx : 0 < X.x) (hj : FarSum.profileFactor a X ≤ J)
    (hW : W * FarSum.profileFactor a X ≤ J) (j : ℕ) : (W : ℝ) ≤ H a J X j := by
  have ht := FarSum.profile_clock ha hx hj
  have hw := FarSum.profile_weight ha hx
  have hs := ht.lower_scaled hw j
  rw [div_mul_eq_mul_div, le_div_iff₀ ht.J_pos, one_mul, mul_comm] at hs
  exact (mul_le_mul_iff_left₀ hw.B_pos).mp (hW.trans hs)

theorem count_bound (ha : 1 < a) (hx : 0 < X.x) (hj : FarSum.profileFactor a X ≤ J)
    (hW : W * FarSum.profileFactor a X ≤ J)
    (hs : ∀ m ≤ 4*N, w m ≤ wait a J X (m/4) + W) (hjN : j < N) :
    (count w j : ℝ) ≤ factor a * H a J X j := by
  have hw := FarSum.profile_weight ha hx
  have ht := FarSum.profile_clock ha hx hj
  have h₁ : 1 ≤ H a J X j := (hw.base_ge_one hj j).trans (ht.lower j)
  have h₂ : H a J X j ≤ 2*a * H a J X j :=
    le_mul_of_one_le_left (ht.positive hw j).le (by linarith)
  have hw' (i : ℕ) (hi : i ≤ 4*N) : (w i : ℝ) ≤ 2 * H a J X (i/4) := by
    have hx' : (w i : ℝ) ≤ H a J X (i/4) + W := by
      change (w i : ℝ) ≤ ↑(wait a J X (i/4)) + W
      exact_mod_cast hs i hi
    linarith only [hx', H_bound ha hx hj hW (i/4)]
  rw [count_eq, Nat.cast_sum]
  calc
    _ ≤ ∑ _r ∈ range 4, (3+4*a) * H a J X j := by
      apply sum_le_sum
      intro r hr
      have hr' := mem_range.mp hr
      have hm := hw' (4*j+r) (by omega)
      rw [show (4*j+r)/4 = j by omega] at hm
      have hm' := hw' (4*j+r+1) (by omega)
      have hn : H a J X ((4*j+r+1)/4) ≤ 2*a * H a J X j := by
        rcases (show (4*j+r+1)/4 = j ∨ (4*j+r+1)/4 = j+1 by omega) with h | h
        · rwa [h]
        · rw [h]
          exact H_succ ha hx hj j
      rw [length, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      linarith only [hm, hm', hn, h₁]
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, factor]
      norm_num
      ring


/-- The comparison with the moving marked periods on complete generations.
No statement about variation of the actual means is among these hypotheses. -/
def Tracks {ι : Type*} [Fintype ι] (p : Parameters) (N : ℕ) (w : ℕ → ℕ)
    (A : ℕ → Far.Arc ι) (b : ℝ) (g : ℕ → Guide) : Prop :=
  ∀ j < N, Follows p (layout N w j (cut w j)) (g j)
    (fun k => segment (A (cut w j+k)) b) (count w j-1)

/-- Far-future bound for any partial chronological path in the finite trial.
The outgoing-step convention handles all joins. The wait window W and guide
bounds can be fixed after the band width. The frequency scale, cutoff and
propagated pair are all quantified after the lower threshold for J. -/
theorem profile_trial {P δ : ℝ} (ha : 1 < a) (hx : 0 < X.x)
    (M : ℝ) (hP : 0 < P) (Q : ℝ) (hδ : 0 < δ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ W : ℕ, ∀ p : Parameters, p.M = M → 8 ≤ p.pieces →
      ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∀ J ≥ J₀,
      ∀ {N : ℕ} {w : ℕ → ℕ} {μ β E L D b : ℝ} {R : ℕ} {Ω : Label → ℝ}
        {A : ℕ → Far.Arc (Mode N)} {g : ℕ → Guide} {i : Mode N}
        {y : ℕ → Gluing.Pair} {first stop : ℕ},
        0 < μ → Far.Arc.control μ β E L ≤ p.M → D ≤ p.M →
        (∀ m ≤ 4*N, w m ≤ wait a J X (m/4) + W) →
        Frequencies.Admissible R Ω → Far.Scaled R Ω a w A →
        P * a^i.val.1 ≤ Ω i.val → Ω i.val ≤ Q * a^i.val.1 →
        (∀ k < cut w N, Far.Arc.Valid μ β E L D b (A k)) →
        Tracks p N w A b g →
        (∀ k < cut w N, y (k+1) = (A k).action b i (y k)) →
        cut w (min N (i.val.1+K+1)) ≤ first → first ≤ stop → stop ≤ cut w N →
        Distortion (δ * H a J X i.val.1) (pairSq (y first)) (pairSq (y stop)) := by
  obtain ⟨K₀, hk⟩ := profile_path ha hx M (Frequencies.scaleBound_pos hP Q).le
    (factor_ge_one ha) hδ
  refine ⟨K₀, ?_⟩
  intro K hK W p hp hp'
  obtain ⟨J₀, h₀, hh⟩ := hk K hK p hp
  let B := FarSum.profileFactor a X
  refine ⟨max J₀ (max B (W*B)), h₀.trans (le_max_left ..), ?_⟩
  intro J hJ N w μ β E L D b R Ω A g i y first stop
    hμ hm hd hw had hs hl hu hv ht hy hf hle hstop
  have hj := (le_max_left ..).trans hJ
  have hb := (le_max_left ..).trans ((le_max_right ..).trans hJ)
  have hW := (le_max_right ..).trans ((le_max_right ..).trans hJ)
  rcases hle.eq_or_lt with heq | hne
  · subst stop
    have hpos := (FarSum.profile_clock ha hx hb).positive (FarSum.profile_weight ha hx) i.val.1
    exact (Distortion.refl _).mono (sizeSq_nonneg _ _) (sizeSq_nonneg _ _)
      (mul_nonneg hδ.le hpos.le)
  obtain ⟨j₀, rounds, hrun⟩ := split_run hne hstop
  let B₀ := beginAt w first j₀
  let q := lastIndex w first stop j₀
  let tags := fun r => layout N w (j₀+r) (B₀ r)
  let guides := fun r => (g (j₀+r)).shift (B₀ r - cut w (j₀+r))
  have hpart : ∀ r ≤ rounds, Piece N w (j₀+r) (B₀ r) (q r) :=
    fun _ hr => hrun.piece hr
  have hfar := hrun.far hf
  have hrate : ∀ r ≤ rounds, ∀ k ≤ q r, (A (B₀ r+k)).ρ i ≤
      FarSum.freq a (Frequencies.scaleBound P Q) i.val.1 (j₀+r) :=
    fun r hr _ hk' => (hpart r hr).freq_le (zero_lt_one.trans ha) had hs i hl hu
      (by omega) hk'
  have hcount : ∀ r ≤ rounds, ↑(q r + 1) ≤ factor a * H a J X (j₀+r) := by
    intro r hr
    have h := hpart r hr
    exact le_trans (Nat.cast_le.mpr h.count_le) (count_bound ha hx hb hW hw h.generation)
  have result := hh J hj (N := rounds) (first := B₀) (n := q) (r := tags)
    (g := guides) (U := A) (i := i) (y := y) hμ hm hd (Nat.le_of_lt hfar)
    (fun _ hr => hrun.link hr)
    (fun r hr k hk' => hv _ ((hpart r hr).valid hk'))
    (fun r hr k hk' => hy _ ((hpart r hr).valid hk'))
    (fun r hr => (hpart r hr).tags hp')
    (fun r hr => (hpart r hr).restrict_guide (ht _ (hpart r hr).generation))
    hrate hcount
  dsimp only [B₀, q] at result
  rw [hrun.block_eq le_rfl, hrun.start_eq, hrun.finish_eq] at result
  exact result

end Kirchhoff.Gevrey.MeanTransfer.Path

#print axioms Kirchhoff.Gevrey.MeanTransfer.Path.Piece.tags
#print axioms Kirchhoff.Gevrey.MeanTransfer.Path.Piece.freq_le
#print axioms Kirchhoff.Gevrey.MeanTransfer.Path.count_bound
#print axioms Kirchhoff.Gevrey.MeanTransfer.Path.profile_trial
