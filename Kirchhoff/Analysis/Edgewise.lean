module

public import Kirchhoff.Analysis.Clock
public import Kirchhoff.Analysis.Terminal

@[expose] public section

/-!
# Joint convergence of the physical edge clocks and the modal trajectories

The finite duration bounds are imposed in generation units, one short arc
at a time. All four edge clocks and the modal limit are extracted using the
same subsequence. In particular the estimates on the two sides of a moving
join apply at the limiting join itself.
-/

noncomputable section

set_option linter.concreteInstances false

namespace Kirchhoff.Terminal.Approximation

open Set Filter Cascade
open scoped Topology

variable {β E a R l u : ℝ} {J C : ℕ} {wait : ℕ → ℕ} {dt : ℕ → ℕ → ℝ}
    (P : Approximation β E)

/-- Bounds on a closed interval of a retained edge. -/
def EdgeBounds (X V : ℝ → ℕ → ℝ) (d : ℕ → ℝ) (e : ℕ → Fin 4 → ℝ)
    (F : ℕ → Fin 4 → Finset ℕ) : Prop :=
  ∀ j r, ∀ t ∈ Icc (edgeStart d e j r) (edgeStart d e j r + e j r),
    (E / 2 ≤ ∑ n ∈ F j r, (X t n ^ 2 + V t n ^ 2) ∧
      (∑ n ∈ F j r, (X t n ^ 2 + V t n ^ 2)) ≤ 2 * P.bound) ∧
      ∀ n ∉ F j r, |X t n| ≤ P.A n ∧ |V t n| ≤ P.A n

/-- The physical times of the finite trajectories, including every edge
entry and exit, converge to the corresponding sums of the limiting
durations. -/
def ClockLimits (w : P.Extraction) (v : ℕ → Fin 4 → ℝ)
    (wait : ℕ → ℕ) (dt : ℕ → ℕ → ℝ) : Prop :=
  Tendsto (fun n => Clock.elapsed (dt (w.φ n)) (Trial.offset wait (4*w.φ n))) atTop (𝓝 w.T) ∧
  ∀ j (r : Fin 4),
    Tendsto (fun n => Clock.elapsed (dt (w.φ n)) (Trial.offset wait (4*j+r.val)))
      atTop (𝓝 (edgeStart w.d v j r)) ∧
    Tendsto (fun n => Clock.elapsed (dt (w.φ n)) (Trial.offset wait (4*j+r.val+1)))
      atTop (𝓝 (edgeStart w.d v j r + v j r))

theorem clockLimits_of_edges {w : P.Extraction} {v : ℕ → Fin 4 → ℝ}
    (hd : P.d = Clock.duration wait dt)
    (hv : ∀ j r, Tendsto (fun n => Clock.edge wait dt (w.φ n) j r) atTop (𝓝 (v j r))) :
    P.ClockLimits w v wait dt := by
  constructor
  · apply w.lim_end.congr'
    refine Eventually.of_forall fun n => ?_
    rw [hd]
    exact Clock.start_eq wait dt (le_refl (w.φ n))
  intro j r
  have he : Tendsto (fun n => edgeStart (P.d (w.φ n)) (Clock.edge wait dt (w.φ n)) j r)
      atTop (𝓝 (edgeStart w.d v j r)) :=
    (Duration.tendsto_start (D := P.d ∘ w.φ) w.lim_d j).add
      (tendsto_finsetSum (f := fun i n => Clock.edge wait dt (w.φ n) j i) (a := v j)
        (Finset.univ.filter (· < r)) (fun i _ => hv j i))
  have htail := w.strict.tendsto_atTop.eventually (eventually_gt_atTop j)
  constructor
  · refine he.congr' ?_
    filter_upwards [htail] with n hn
    rw [hd, Clock.edgeStart_eq wait dt hn r]
  · refine (he.add (hv j r)).congr' ?_
    filter_upwards [htail] with n hn
    rw [hd, Clock.edgeEnd_eq wait dt hn r]

/-- Positive lengths on all four edges, joint time convergence and packet
bounds hold for one and the same extraction. Here `F` can be just the
set of integer indices carried by the active subsystem of the edge. -/
theorem limit_clock [Growth] (hJ : 1 ≤ J) (ha : 1 < a) (hR : 0 < R) (hl : 0 < l) (hlu : l ≤ u)
    (hw : ∀ m, wait m ∈ Icc (Waiting.base J m) (Waiting.base J m + C))
    (hdt : ∀ N m, m < 4*N → ∀ k, k < Trial.length wait m →
      dt N (Trial.offset wait m + k) ∈ Icc (l / (R*a^(m/4))) (u / (R*a^(m/4))))
    (hd : P.d = Clock.duration wait dt) (F : ℕ → Fin 4 → Finset ℕ)
    (hp : ∀ N j, j < N → ∀ r : Fin 4,
      ∀ t ∈ Icc (edgeStart (P.d N) (Clock.edge wait dt N) j r)
        (edgeStart (P.d N) (Clock.edge wait dt N) j r + Clock.edge wait dt N j r),
        ∀ n ∉ F j r, |P.X N t n| ≤ P.A n ∧ |P.V N t n| ≤ P.A n) :
    ∃ (w : P.Extraction) (v : ℕ → Fin 4 → ℝ),
      P.Witness w ∧
      (∀ j r, Tendsto (fun n => Clock.edge wait dt (w.φ n) j r) atTop (𝓝 (v j r))) ∧
      (∀ j r, v j r ∈ Icc (Clock.lower J a R l j / 4) (Clock.upper J C a R u j / 4)) ∧
      (∀ j r, 0 < v j r) ∧ Duration.total v = w.d ∧
      P.ClockLimits w v wait dt ∧ P.EdgeBounds w.x w.v w.d v F := by
  have he (N j : ℕ) (r : Fin 4) : 0 ≤ Clock.edge wait dt N j r := by
    by_cases hj : j < N
    · exact (div_nonneg (Clock.lower_pos hJ ha hR hl j).le (by norm_num)).trans
        (Clock.edge_bounds (dt := dt) hJ ha hR hl hlu hw (hdt N) hj r).1
    · simp [Clock.edge,hj]
  have heq (N j : ℕ) : Duration.total (Clock.edge wait dt N) j = P.d N j := by rw [hd]; rfl
  obtain ⟨w,v,hwh,hv,_,hs,hpack⟩ := P.limit_packets (Clock.edge wait dt) he heq F hp
  have hvb (j : ℕ) (r : Fin 4) :
      v j r ∈ Icc (Clock.lower J a R l j / 4) (Clock.upper J C a R u j / 4) := by
    refine isClosed_Icc.mem_of_tendsto (hv j r) ?_
    filter_upwards [w.strict.tendsto_atTop.eventually (eventually_gt_atTop j)] with n hn
    exact Clock.edge_bounds (dt := dt) hJ ha hR hl hlu hw (hdt (w.φ n)) hn r
  exact ⟨w,v,hwh,hv,hvb,fun j r => (div_pos (Clock.lower_pos hJ ha hR hl j)
    (by norm_num)).trans_le (hvb j r).1,hs,P.clockLimits_of_edges hd hv,hpack⟩

/-- Every time in a complete closed generation lies on at least one closed
edge. No disjointness convention at the common mark is necessary. -/
theorem covered_by_edge {L : ℕ} (hL : 0 < L) {e : ℕ → Fin L → ℝ} {d : ℕ → ℝ}
    (he : Duration.total e = d) {t : ℝ} {j : ℕ}
    (ht : t ∈ Icc (Duration.start d j) (Duration.start d (j+1))) :
    ∃ r : Fin L, t ∈ Icc (edgeStart d e j r) (edgeStart d e j r + e j r) := by
  let S (k : ℕ) := Finset.univ.filter (fun i : Fin L => i.val < k)
  let f (k : ℕ) := Duration.start d j + ∑ i ∈ S k, e j i
  have h0 : f 0 = Duration.start d j := by simp [f, S]
  have hlast : f L = Duration.start d (j+1) := by
    have hS : S L = Finset.univ := by ext i; simp [S]
    rw [Duration.start_succ, ← congrFun he j]
    simp only [f,hS,Duration.total]
  obtain ⟨k,_,hk,hk'⟩ := Clock.covered (f := f) hL (by rwa [h0,hlast])
  let r : Fin L := ⟨k,hk⟩
  have hstart : f k = edgeStart d e j r := rfl
  have hS : S (k+1) = insert r (S k) := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, show r.val = k from rfl]
    omega
  have hnot : r ∉ S k := by simp [r,S]
  have hend : f (k+1) = edgeStart d e j r + e j r := by
    rw [← hstart]
    unfold f
    rw [hS, Finset.sum_insert hnot]
    ring
  exact ⟨r, by rwa [hstart,hend] at hk'⟩

variable {P} {w : P.Extraction} {v : ℕ → Fin 4 → ℝ} {F : ℕ → Fin 4 → Finset ℕ}

/-- At every time, the active lower bound holds on the support of a
single edge. -/
theorem EdgeBounds.at_time (h : P.EdgeBounds w.x w.v w.d v F)
    (he : Duration.total v = w.d) {t : ℝ} (ht : t ∈ Ico 0 w.T) :
    let j := Duration.generation w.d t
    ∃ r : Fin 4, t ∈ Icc (edgeStart w.d v j r) (edgeStart w.d v j r + v j r) ∧
      E / 2 ≤ ∑ n ∈ F j r, (w.x t n ^ 2 + w.v t n ^ 2) := by
  obtain ⟨r,hr⟩ := covered_by_edge (by decide) he
    (Ico_subset_Icc_self (Duration.generation_mem w.sum ht))
  exact ⟨r,hr,(h _ r t hr).1.1⟩

end Kirchhoff.Terminal.Approximation
