module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Accumulation of the generation times

Finite truncations are extended by zero after the last generation. The positive
lower estimate is used only on the retained prefix. All limiting variables are
taken on one subsequence, before restricting to a compact time interval.
-/

noncomputable section

namespace Kirchhoff.Duration

open Set Filter
open scoped Topology Classical

/-- Physical time at the beginning of generation `j`. -/
def start (d : ℕ → ℝ) (j : ℕ) : ℝ := ∑ k ∈ Finset.range j, d k

/-- An interior join is assigned to the following generation. The value
outside the union of the generations is immaterial. -/
def generation (d : ℕ → ℝ) (t : ℝ) : ℕ :=
  if h : ∃ j, t < start d (j + 1) then Nat.find h else 0

@[simp] theorem start_zero (d : ℕ → ℝ) : start d 0 = 0 := by simp [start]

theorem start_succ (d : ℕ → ℝ) (j : ℕ) : start d (j + 1) = start d j + d j :=
  Finset.sum_range_succ d j

variable {d : ℕ → ℝ} {D : ℕ → ℕ → ℝ} {t : ℝ} {j : ℕ}

theorem strictMono_start (hp : ∀ k, 0 < d k) : StrictMono (start d) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [start_succ]
  exact lt_add_of_pos_right _ (hp k)

theorem tendsto_start_tsum (hs : Summable d) :
    Tendsto (start d) atTop (𝓝 (∑' k, d k)) :=
  hs.hasSum.tendsto_sum_nat

theorem start_lt_tsum (hp : ∀ k, 0 < d k) (hs : Summable d) (j : ℕ) :
    start d j < ∑' k, d k :=
  (strictMono_start hp (Nat.lt_succ_self j)).trans_le
    (hs.sum_le_tsum _ (fun k _ => (hp k).le))

theorem tsum_pos (hp : ∀ k, 0 < d k) (hs : Summable d) : 0 < ∑' k, d k := by
  simpa using start_lt_tsum hp hs 0

theorem tendsto_start_left (hp : ∀ k, 0 < d k) (hs : Summable d) :
    Tendsto (start d) atTop (𝓝[<] (∑' k, d k)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_start_tsum hs, Eventually.of_forall (start_lt_tsum hp hs)⟩

/-- The active generation covers every time before the limit, including joins. -/
theorem generation_mem (hs : Summable d) (ht : t ∈ Ico 0 (∑' k, d k)) :
    t ∈ Ico (start d (generation d t)) (start d (generation d t + 1)) := by
  have h : ∃ j, t < start d (j + 1) :=
    ((tendsto_start_tsum hs).comp (tendsto_add_atTop_nat 1) |>.eventually
      (eventually_gt_nhds ht.2)).exists
  rw [generation, dite_eq_left h]
  refine ⟨?_, Nat.find_spec h⟩
  by_cases h0 : Nat.find h = 0
  · simpa [h0] using ht.1
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rw [hk]
  exact le_of_not_gt (Nat.find_min h (m := k) (hk ▸ Nat.lt_succ_self k))

theorem generation_eq (hp : ∀ k, 0 < d k) (ht : t ∈ Ico (start d j) (start d (j+1))) :
    generation d t = j := by
  have h : ∃ k, t < start d (k + 1) := ⟨j, ht.2⟩
  rw [generation, dite_eq_left h]
  apply le_antisymm (Nat.find_min' h ht.2)
  exact Nat.le_of_lt_succ ((strictMono_start hp).lt_iff_lt.mp (ht.1.trans_lt (Nat.find_spec h)))

@[simp] theorem generation_start (hp : ∀ k, 0 < d k) (j : ℕ) :
    generation d (start d j) = j :=
  generation_eq hp ⟨le_rfl, strictMono_start hp (Nat.lt_succ_self j)⟩

/-- Eventually the whole interval up to any fixed generation is in the past. -/
theorem tendsto_generation (hp : ∀ k, 0 < d k) (hs : Summable d) :
    Tendsto (generation d) (𝓝[<] (∑' k, d k)) atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [(eventually_gt_nhds (start_lt_tsum hp hs k)).filter_mono
    (nhdsWithin_le_nhds (s := Iio (∑' n, d n))), self_mem_nhdsWithin] with t hkt ht
  have h0 : 0 ≤ start d k := by
    simpa using (strictMono_start hp).monotone (Nat.zero_le k)
  have h := generation_mem hs (t := t) ⟨h0.trans hkt.le, ht⟩
  exact Nat.le_of_lt_succ ((strictMono_start hp).lt_iff_lt.mp (hkt.trans h.2))

/-- Bounds valid at either end of a generation, without a convention at the join. -/
theorem time_remaining (hp : ∀ k, 0 < d k) (hs : Summable d)
    (ht : t ∈ Icc (start d j) (start d (j + 1))) :
    d (j + 1) ≤ (∑' k, d k) - t ∧ (∑' k, d k) - t ≤ ∑' k, d (j + k) := by
  constructor
  · have h := start_lt_tsum hp hs (j+1+1)
    rw [start_succ d (j+1)] at h
    linarith [ht.2]
  · have h : start d j + (∑' k, d (j + k)) = ∑' k, d k := by
      simpa only [start, Nat.add_comm j] using hs.sum_add_tsum_nat_add j
    linarith [ht.1]

/-- Time at a fixed mark passes to the limit along any compatible subsequence. -/
theorem tendsto_start (h : ∀ k, Tendsto (fun n => D n k) atTop (𝓝 (d k))) (j : ℕ) :
    Tendsto (fun n => start (D n) j) atTop (𝓝 (start d j)) :=
  tendsto_finsetSum (f := fun k n => D n k) (Finset.range j) (fun k _ => h k)

theorem eventually_lt_start (h : ∀ k, Tendsto (fun n => D n k) atTop (𝓝 (d k)))
    (ht : t < start d j) : ∀ᶠ n in atTop, t < start (D n) j :=
  (tendsto_start h j).eventually (eventually_gt_nhds ht)

theorem eventually_mem_Ico (h : ∀ k, Tendsto (fun n => D n k) atTop (𝓝 (d k)))
    (ht : t ∈ Ioo (start d j) (start d (j + 1))) :
    ∀ᶠ n in atTop, t ∈ Ico (start (D n) j) (start (D n) (j + 1)) := by
  filter_upwards [(tendsto_start h j).eventually (eventually_lt_nhds ht.1),
    eventually_lt_start h ht.2] with n h₁ h₂ using ⟨h₁.le, h₂⟩

theorem eventually_mem_Icc (h : ∀ k, Tendsto (fun n => D n k) atTop (𝓝 (d k)))
    (ht : t ∈ Ico 0 (∑' k, d k)) (hs : Summable d) :
    ∃ j, t < start d j ∧ ∀ᶠ n in atTop, Icc 0 t ⊆ Ico 0 (start (D n) j) := by
  obtain ⟨j, hj⟩ := ((tendsto_start_tsum hs).eventually (eventually_gt_nhds ht.2)).exists
  refine ⟨j, hj, ?_⟩
  filter_upwards [eventually_lt_start h hj] with n hn x hx using ⟨hx.1, hx.2.trans_lt hn⟩

/-- Every point of the closed limiting interval can be obtained from points
of the corresponding closed finite intervals. In particular this works when
the location of a join approaches the limiting join from alternating sides. -/
theorem approx_mem_Icc (h : ∀ k, Tendsto (fun n => D n k) atTop (𝓝 (d k)))
    (hp : ∀ᶠ n in atTop, 0 ≤ D n j)
    (ht : t ∈ Icc (start d j) (start d (j + 1))) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) ∧
      ∀ᶠ n in atTop, u n ∈ Icc (start (D n) j) (start (D n) (j+1)) := by
  refine ⟨fun n => max (start (D n) j) (min t (start (D n) (j+1))), ?_, ?_⟩
  · simpa only [min_eq_left ht.2, max_eq_right ht.1] using
      (tendsto_start h j).max ((tendsto_const_nhds (x := t)).min (tendsto_start h (j+1)))
  · filter_upwards [hp] with n hn
    rw [start_succ]
    exact ⟨le_max_left _ _, max_le (le_add_of_nonneg_right hn) (min_le_right _ _)⟩

/-- Countable simultaneous extraction, used both for generations and for the
individual edges in each generation. The two offsets are kept on this very
same subsequence. -/
theorem diagonal {ι : Type*} [Countable ι] {B G : ℕ → ℝ} {v : ℕ → ι → ℝ}
    {u : ι → ℝ} {bmax gmax : ℝ}
    (hB : ∀ N, B N ∈ Icc 0 bmax) (hG : ∀ N, G N ∈ Icc 0 gmax)
    (hv : ∀ N i, v N i ∈ Icc 0 (u i)) :
    ∃ (φ : ℕ → ℕ) (b g : ℝ) (w : ι → ℝ), StrictMono φ ∧
      b ∈ Icc 0 bmax ∧ g ∈ Icc 0 gmax ∧
      Tendsto (B ∘ φ) atTop (𝓝 b) ∧ Tendsto (G ∘ φ) atTop (𝓝 g) ∧
      (∀ i, Tendsto (fun n => v (φ n) i) atTop (𝓝 (w i))) ∧
      ∀ i, w i ∈ Icc 0 (u i) := by
  have hS : IsCompact ((Icc 0 bmax) ×ˢ (Icc 0 gmax) ×ˢ
      (univ.pi (fun i => Icc 0 (u i)))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_univ_pi (fun _ => isCompact_Icc)))
  obtain ⟨⟨b,g,w⟩, hm, φ, hφ, hl⟩ :=
    hS.isSeqCompact (x := fun n => (B n, G n, v n))
      (fun n => ⟨hB n, hG n, Set.mem_pi.mpr (fun i _ => hv n i)⟩)
  exact ⟨φ,b,g,w,hφ,hm.1,hm.2.1,hl.fst_nhds,hl.snd_nhds.fst_nhds,
    tendsto_pi_nhds.mp hl.snd_nhds.snd_nhds,fun i => Set.mem_pi.mp hm.2.2 i (mem_univ _)⟩

/-- Zero padding turns a variable terminal sum into a sum over a fixed index set. -/
theorem start_eq_tsum {n : ℕ} (hz : ∀ j, n ≤ j → d j = 0) :
    start d n = ∑' j, d j := by
  exact (tsum_eq_sum (s := Finset.range n)
    (fun j hj => hz j (not_lt.mp (by simpa only [Finset.mem_range] using hj)))).symm

theorem duration_bounds {lo hi : ℕ → ℝ} (hlo : ∀ j, 0 < lo j)
    (hd : ∀ N j, j < N → D N j ∈ Icc (lo j) (hi j))
    (hz : ∀ N j, N ≤ j → D N j = 0) (N j : ℕ) :
    D N j ∈ Icc 0 (hi j) := by
  by_cases hj : j < N
  · exact ⟨(hlo j).le.trans (hd N j hj).1, (hd N j hj).2⟩
  · rw [hz N j (not_lt.mp hj)]
    have h := hd (j + 1) j (Nat.lt_succ_self _)
    exact ⟨le_rfl, (hlo j).le.trans (h.1.trans h.2)⟩

/-- Lower duration bounds survive because each fixed generation is eventually
retained. A common summable majorant then identifies the end-time limit. -/
theorem limit_durations {lo hi : ℕ → ℝ} {φ : ℕ → ℕ}
    (hlo : ∀ j, 0 < lo j) (hhi : Summable hi)
    (hd : ∀ N j, j < N → D N j ∈ Icc (lo j) (hi j))
    (hz : ∀ N j, N ≤ j → D N j = 0)
    (hφ : StrictMono φ) (h : ∀ j, Tendsto (fun n => D (φ n) j) atTop (𝓝 (d j))) :
    (∀ j, d j ∈ Icc (lo j) (hi j)) ∧ Summable d ∧
    Tendsto (fun n => start (D (φ n)) (φ n)) atTop (𝓝 (∑' j, d j)) := by
  have hlim (j : ℕ) : d j ∈ Icc (lo j) (hi j) := by
    refine isClosed_Icc.mem_of_tendsto (h j) ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop j)]
      with n hn using hd (φ n) j hn
  refine ⟨hlim, Summable.of_nonneg_of_le (fun j => (hlo j).le.trans (hlim j).1)
      (fun j => (hlim j).2) hhi, ?_⟩
  simp_rw [start_eq_tsum (hz _)]
  refine tendsto_tsum_of_dominated_convergence (f := fun n => D (φ n)) hhi h ?_
  refine Eventually.of_forall fun n j => ?_
  have hnj := duration_bounds hlo hd hz (φ n) j
  rw [Real.norm_eq_abs, abs_of_nonneg hnj.1]
  exact hnj.2

/-- Extract both terminal offsets and all fixed generation durations, with
the end times converging to the finite sum of the limiting durations. -/
theorem extract {B G lo hi : ℕ → ℝ} {d : ℕ → ℕ → ℝ} {bmax gmax : ℝ}
    (hB : ∀ N, B N ∈ Icc 0 bmax) (hG : ∀ N, G N ∈ Icc 0 gmax)
    (hlo : ∀ j, 0 < lo j) (hhi : Summable hi)
    (hd : ∀ N j, j < N → d N j ∈ Icc (lo j) (hi j))
    (hz : ∀ N j, N ≤ j → d N j = 0) :
    ∃ (φ : ℕ → ℕ) (b g : ℝ) (δ : ℕ → ℝ), StrictMono φ ∧
      b ∈ Icc 0 bmax ∧ g ∈ Icc 0 gmax ∧
      Tendsto (B ∘ φ) atTop (𝓝 b) ∧ Tendsto (G ∘ φ) atTop (𝓝 g) ∧
      (∀ j, Tendsto (fun n => d (φ n) j) atTop (𝓝 (δ j))) ∧
      (∀ j, δ j ∈ Icc (lo j) (hi j)) ∧ Summable δ ∧
      Tendsto (fun n => start (d (φ n)) (φ n)) atTop (𝓝 (∑' j, δ j)) := by
  obtain ⟨φ,b,g,δ,hφ,hb,hg,hB',hG',hδ,_⟩ :=
    diagonal hB hG (duration_bounds hlo hd hz)
  exact ⟨φ,b,g,δ,hφ,hb,hg,hB',hG',hδ,limit_durations hlo hhi hd hz hφ hδ⟩

/-- Edge durations are indexed by the generation and the edge within it. -/
def total {L : ℕ} (e : ℕ → Fin L → ℝ) (j : ℕ) : ℝ := ∑ r, e j r

/-- Refine a subsequence recording the generation limits to record every
edge duration as well. All previous convergences are retained by composition
with the returned strict map. -/
theorem refine_edges {L : ℕ} {e : ℕ → ℕ → Fin L → ℝ} {hi : ℕ → ℝ}
    {φ : ℕ → ℕ} (he : ∀ N j r, 0 ≤ e N j r)
    (hhi : ∀ N j, total (e N) j ≤ hi j)
    (h : ∀ j, Tendsto (fun n => total (e (φ n)) j) atTop (𝓝 (d j))) :
    ∃ (ψ : ℕ → ℕ) (u : ℕ → Fin L → ℝ), StrictMono ψ ∧
      (∀ j r, Tendsto (fun n => e (φ (ψ n)) j r) atTop (𝓝 (u j r))) ∧
      (∀ j r, u j r ∈ Icc 0 (hi j)) ∧ total u = d := by
  have hbox (n : ℕ) (p : ℕ × Fin L) : e (φ n) p.1 p.2 ∈ Icc 0 (hi p.1) := by
    refine ⟨he _ _ _, le_trans ?_ (hhi (φ n) p.1)⟩
    exact Finset.single_le_sum (f := e (φ n) p.1) (fun r _ => he _ _ r)
      (Finset.mem_univ _)
  have h0 : ∀ _ : ℕ, (0 : ℝ) ∈ Icc 0 0 := fun _ => ⟨le_rfl,le_rfl⟩
  obtain ⟨ψ,_,_,w,hψ,_,_,_,_,hw,hbw⟩ :=
    diagonal (ι := ℕ × Fin L) (B := fun _ => 0) (G := fun _ => 0)
      (v := fun n p => e (φ n) p.1 p.2) (u := fun p => hi p.1) h0 h0 hbox
  refine ⟨ψ,fun j r => w (j,r),hψ,fun j r => hw (j,r),fun j r => hbw (j,r),?_⟩
  funext j
  exact tendsto_nhds_unique
    (tendsto_finsetSum (f := fun r n => e (φ (ψ n)) j r) (a := fun r => w (j,r))
      Finset.univ (fun r _ => hw (j,r))) ((h j).comp hψ.tendsto_atTop)

/-- Joint extraction with offsets, all fixed edges, all complete generations
and the terminal time. The edge data are nonnegative and need be bounded
only through the total length of their generation. -/
theorem extract_edges {L : ℕ} {e : ℕ → ℕ → Fin L → ℝ}
    {B G lo hi : ℕ → ℝ} {bmax gmax : ℝ}
    (hB : ∀ N, B N ∈ Icc 0 bmax) (hG : ∀ N, G N ∈ Icc 0 gmax)
    (hlo : ∀ j, 0 < lo j) (hhi : Summable hi)
    (he : ∀ N j r, 0 ≤ e N j r)
    (hd : ∀ N j, j < N → total (e N) j ∈ Icc (lo j) (hi j))
    (hz : ∀ N j, N ≤ j → total (e N) j = 0) :
    ∃ (φ : ℕ → ℕ) (b g : ℝ) (u : ℕ → Fin L → ℝ), StrictMono φ ∧
      b ∈ Icc 0 bmax ∧ g ∈ Icc 0 gmax ∧
      Tendsto (B ∘ φ) atTop (𝓝 b) ∧ Tendsto (G ∘ φ) atTop (𝓝 g) ∧
      (∀ j r, Tendsto (fun n => e (φ n) j r) atTop (𝓝 (u j r))) ∧
      (∀ j r, u j r ∈ Icc 0 (hi j)) ∧
      (∀ j, Tendsto (fun n => total (e (φ n)) j) atTop (𝓝 (total u j))) ∧
      (∀ j, total u j ∈ Icc (lo j) (hi j)) ∧ Summable (total u) ∧
      Tendsto (fun n => start (total (e (φ n))) (φ n)) atTop (𝓝 (∑' j, total u j)) := by
  obtain ⟨φ,b,g,δ,hφ,hb,hg,hB',hG',hδ,hδ',hs,hT⟩ :=
    extract (d := fun N => total (e N)) hB hG hlo hhi hd hz
  have hu (N j : ℕ) : total (e N) j ≤ hi j :=
    (duration_bounds (D := fun N => total (e N)) hlo hd hz N j).2
  obtain ⟨ψ,u,hψ,hv,hv',rfl⟩ := refine_edges (φ := φ) he hu hδ
  exact ⟨φ ∘ ψ,b,g,u,hφ.comp hψ,hb,hg,hB'.comp hψ.tendsto_atTop,hG'.comp hψ.tendsto_atTop,
    hv,hv',fun j => (hδ j).comp hψ.tendsto_atTop,hδ',hs,hT.comp hψ.tendsto_atTop⟩

/-- Closed conditions on the approximants persist on the entire closed
generation, including both limiting endpoints. The convergence assumption
accepts moving evaluation times, as supplied by compact uniform convergence
and continuity, or by pointwise convergence and equicontinuity. -/
theorem transfer_Icc {X : Type*} [TopologicalSpace X] {s : Set X}
    {f : ℕ → ℝ → X} {g : ℝ → X} (hc : IsClosed s)
    (h : ∀ k, Tendsto (fun n => D n k) atTop (𝓝 (d k)))
    (hp : ∀ᶠ n in atTop, 0 ≤ D n j)
    (hm : ∀ᶠ n in atTop, ∀ v ∈ Icc (start (D n) j) (start (D n) (j+1)), f n v ∈ s)
    (ht : t ∈ Icc (start d j) (start d (j + 1)))
    (hf : ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) →
      Tendsto (fun n => f n (u n)) atTop (𝓝 (g t))) : g t ∈ s := by
  obtain ⟨u,hu,hv⟩ := approx_mem_Icc h hp ht
  apply hc.mem_of_tendsto (hf u hu)
  filter_upwards [hm,hv] with n hn hvn using hn (u n) hvn

end Kirchhoff.Duration
