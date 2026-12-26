module

public import Kirchhoff.Analysis.TerminalData
public import Kirchhoff.Cascade.Gaussian
public import Kirchhoff.Cascade.Trial
public import Kirchhoff.Cascade.Waiting

@[expose] public section

/-!
# Physical durations of the four-edge itinerary

The elapsed times below sum the actual short-arc lengths in physical units.
Each complete generation has four edges. The last half-stay of the fourth
edge is counted with the waiting number at the next mark.
-/

noncomputable section

set_option linter.concreteInstances false

namespace Kirchhoff.Clock

open Set Filter Cascade
open scoped Topology

variable {w : ℕ → ℕ} {dt : ℕ → ℕ → ℝ} {N j m k J C : ℕ} {a R l u : ℝ}

/-- Time elapsed before step `s` in physical units. -/
def elapsed (v : ℕ → ℝ) (s : ℕ) : ℝ := ∑ k ∈ Finset.range s, v k

/-- The full physical duration of a single edge. -/
def span (w : ℕ → ℕ) (v : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (Trial.length w m), v (Trial.offset w m + k)

/-- Edge lengths of a finite trajectory, padded by zero beyond the last edge. -/
def edge (w : ℕ → ℕ) (dt : ℕ → ℕ → ℝ) (N j : ℕ) (r : Fin 4) : ℝ :=
  if j < N then span w (dt N) (4*j + r.val) else 0

/-- Duration of one generation, also padded by zero. -/
def duration (w : ℕ → ℕ) (dt : ℕ → ℕ → ℝ) (N : ℕ) : ℕ → ℝ :=
  Duration.total (edge w dt N)

theorem duration_zero (hj : N ≤ j) : duration w dt N j = 0 := by
  simp [duration, Duration.total, edge, not_lt.mpr hj]

theorem elapsed_succ (v : ℕ → ℝ) (s : ℕ) :
    elapsed v (s+1) = elapsed v s + v s := Finset.sum_range_succ ..

theorem elapsed_next (w : ℕ → ℕ) (v : ℕ → ℝ) (m : ℕ) :
    elapsed v (Trial.offset w (m+1)) = elapsed v (Trial.offset w m) + span w v m := by
  rw [Trial.offset_succ, elapsed, Finset.sum_range_add]
  rfl

theorem elapsed_edges (w : ℕ → ℕ) (v : ℕ → ℝ) (m r : ℕ) :
    elapsed v (Trial.offset w (m+r)) = elapsed v (Trial.offset w m) +
      ∑ i ∈ Finset.range r, span w v (m+i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, elapsed_next, ih, Finset.sum_range_succ, add_assoc]

theorem duration_eq (hj : j < N) :
    duration w dt N j = ∑ i ∈ Finset.range 4, span w (dt N) (4*j+i) := by
  simp only [duration, Duration.total, edge, ite_eq_left hj]
  exact Fin.sum_univ_eq_sum_range (fun i => span w (dt N) (4*j+i)) 4

/-- A mark in the limiting argument uses the same physical time as the
stepwise finite solution. This includes the terminal mark at `j=N`. -/
theorem start_eq (w : ℕ → ℕ) (dt : ℕ → ℕ → ℝ) (hj : j ≤ N) :
    Duration.start (duration w dt N) j = elapsed (dt N) (Trial.offset w (4*j)) := by
  induction j with
  | zero => simp [elapsed]
  | succ j ih =>
    rw [Duration.start_succ, ih (Nat.le_of_succ_le hj), duration_eq hj,
      Nat.mul_succ, elapsed_edges]

/-- Consecutive closed time intervals cover the interval from the first
mark to the last one. Both endpoints are included. -/
theorem covered {t : ℝ} {f : ℕ → ℝ} {i n : ℕ} (hin : i < n)
    (ht : t ∈ Icc (f i) (f n)) :
    ∃ k, i ≤ k ∧ k < n ∧ t ∈ Icc (f k) (f (k+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : f n ≤ t
    · exact ⟨n, Nat.le_of_lt_succ hin, Nat.lt_succ_self n, h, ht.2⟩
    · have hlt : i < n := lt_of_le_of_ne (Nat.le_of_lt_succ hin) (by
        rintro rfl
        exact h ht.1)
      obtain ⟨k,hik,hkn,hh⟩ := ih hlt ⟨ht.1,le_of_not_ge h⟩
      exact ⟨k,hik,hkn.trans (Nat.lt_succ_self n),hh⟩

/-- Every time in a finite generation, even at its rightmost join, lies
on an actual step of that generation. -/
theorem step_cover {t : ℝ} (hj : j < N)
    (ht : t ∈ Icc (Duration.start (duration w dt N) j)
      (Duration.start (duration w dt N) (j+1))) :
    ∃ s u : Trial.Node N w, Trial.Step s u ∧ Trial.gen s = j ∧
      t ∈ Icc (elapsed (dt N) (Trial.stamp s)) (elapsed (dt N) (Trial.stamp u)) := by
  rw [start_eq w dt hj.le, start_eq w dt (show j + 1 ≤ N from hj)] at ht
  have hm := Trial.offset_strictMono w
  have hlt : Trial.offset w (4*j) < Trial.offset w (4*(j+1)) := hm (by omega)
  obtain ⟨r,hl,hr,ht'⟩ := covered hlt ht
  obtain ⟨s,u,hs,he⟩ := Trial.step_at (N := N) (hr.trans_le (hm.monotone (by omega)))
  refine ⟨s,u,hs,?_,by rwa [hs.stamp_eq, he]⟩
  have h1 := (Trial.stamp_range s).1
  have h2 := (Trial.stamp_range u).2
  rw [← hs.1,hs.stamp_eq,he] at h2
  rw [he] at h1
  have ha := hm.lt_iff_lt.mp (h1.trans_lt hr)
  have hb := hm.lt_iff_lt.mp (hl.trans_lt (Nat.lt_of_succ_le h2))
  unfold Trial.gen
  omega

/-- The physical lower envelope, uniform in the final generation. -/
def lower [Growth] (J : ℕ) (a R l : ℝ) (j : ℕ) := 4*l*H J j / (R*a^j)

/-- The upper envelope includes the bounded waiting window and one flight
per edge. -/
def upper [Growth] (J C : ℕ) (a R u : ℝ) (j : ℕ) :=
  4*(6+2*(C:ℝ))*u*H J j / (R*a^j)

theorem lower_pos [Growth] (hJ : 1 ≤ J) (ha : 1 < a) (hR : 0 < R) (hl : 0 < l) (j : ℕ) :
    0 < lower J a R l j := by
  have hH := zero_lt_one.trans_le (Gaussian.H_one_le hJ j)
  have ha0 : 0 < a := zero_lt_one.trans ha
  unfold lower
  positivity

theorem upper_summable [Growth] [Speed a] (hJ : 1 ≤ J) (ha : 1 < a) (C : ℕ) (R u : ℝ) :
    Summable (upper J C a R u) := by
  obtain ⟨_,_,h⟩ := Gaussian.duration_bound ha
  have hs : Summable (fun j => H J j / a^j) := by simpa using (h J hJ 0).1
  refine (hs.mul_left (4*(6+2*(C:ℝ))*u / R)).congr fun j => ?_
  unfold upper
  rw [div_mul_div_comm]

theorem length_bounds [Growth] (hJ : 1 ≤ J)
    (hw : ∀ m, w m ∈ Icc (Waiting.base J m) (Waiting.base J m + C)) (m : ℕ) :
    (Trial.length w m : ℝ) ∈ Icc (H J (m/4)) ((6+2*(C:ℝ))*H J (m/4)) := by
  have hs (i : ℕ) : (w i : ℝ) ∈ Icc (H J (i/4)) (H J (i/4) + C) := by
    have h := hw i
    simp only [mem_Icc, Waiting.base] at h
    simp only [mem_Icc, H]
    exact_mod_cast h
  have h1 := Gaussian.H_one_le hJ (m/4)
  have h2 := Gaussian.H_mono J (show (m+1)/4 ≤ m/4+1 by omega)
  have h3 := Gaussian.H_succ_le hJ (m/4)
  rw [Trial.length, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  constructor
  · linarith [(hs m).1, Nat.cast_nonneg (α := ℝ) (w (m+1))]
  · nlinarith [(hs m).2, (hs (m+1)).2, Nat.cast_nonneg (α := ℝ) C]

/-- The duration hypothesis in rescaled coordinates gives a physical
step interval with exactly the denominator used on that edge. -/
theorem step_bound {τ σ : ℕ → ℝ} (ha : 1 < a) (hR : 0 < R)
    (hτ : ∀ m, m < 4*N → ∀ k, k < Trial.length w m →
      τ (Trial.offset w m + k) ∈ Icc l u)
    (hσ : ∀ m, m < 4*N → ∀ k, k < Trial.length w m →
      σ (Trial.offset w m + k) = R*a^(m/4)) :
    ∀ m, m < 4*N → ∀ k, k < Trial.length w m →
      τ (Trial.offset w m + k) / σ (Trial.offset w m + k) ∈
        Icc (l / (R*a^(m/4))) (u / (R*a^(m/4))) := by
  intro m hm k hk
  have ha0 : 0 < a := zero_lt_one.trans ha
  rw [hσ m hm k hk]
  exact ⟨div_le_div_of_nonneg_right (hτ m hm k hk).1 (by positivity),
    div_le_div_of_nonneg_right (hτ m hm k hk).2 (by positivity)⟩

theorem edge_bounds [Growth] (hJ : 1 ≤ J) (ha : 1 < a) (hR : 0 < R) (hl : 0 < l) (hlu : l ≤ u)
    (hw : ∀ m, w m ∈ Icc (Waiting.base J m) (Waiting.base J m + C))
    (hdt : ∀ m, m < 4*N → ∀ k, k < Trial.length w m →
      dt N (Trial.offset w m + k) ∈ Icc (l / (R*a^(m/4))) (u / (R*a^(m/4))))
    (hj : j < N) (r : Fin 4) :
    edge w dt N j r ∈ Icc (lower J a R l j / 4) (upper J C a R u j / 4) := by
  let m := 4*j+r.val
  have ha0 := zero_lt_one.trans ha
  have hu := hl.trans_le hlu
  have hm : m < 4*N := by unfold m; omega
  have hq : m / 4 = j := by unfold m; omega
  have hc := length_bounds hJ hw m
  rw [hq] at hc
  have hs := hdt m hm
  rw [hq] at hs
  rw [edge, ite_eq_left hj, span]
  constructor
  · refine le_trans ?_ (Finset.sum_le_sum
      (s := Finset.range (Trial.length w m))
      (fun k hk => (hs k (Finset.mem_range.mp hk)).1))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc.1 (by positivity : 0 ≤ l / (R*a^j)))
    unfold lower
    exact le_of_eq (by ring)
  · refine le_trans (Finset.sum_le_sum
      (s := Finset.range (Trial.length w m))
      (fun k hk => (hs k (Finset.mem_range.mp hk)).2)) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right hc.2 (by positivity : 0 ≤ u / (R*a^j))) ?_
    unfold upper
    exact le_of_eq (by ring)

/-- The same two constants bound the lengths at every truncation and in
every complete generation, including the four edges of the last generation. -/
theorem bounds [Growth] (hJ : 1 ≤ J) (ha : 1 < a) (hR : 0 < R) (hl : 0 < l) (hlu : l ≤ u)
    (hw : ∀ m, w m ∈ Icc (Waiting.base J m) (Waiting.base J m + C))
    (hdt : ∀ m, m < 4*N → ∀ k, k < Trial.length w m →
      dt N (Trial.offset w m + k) ∈ Icc (l / (R*a^(m/4))) (u / (R*a^(m/4))))
    (hj : j < N) :
    duration w dt N j ∈ Icc (lower J a R l j) (upper J C a R u j) := by
  have he := edge_bounds (dt := dt) hJ ha hR hl hlu hw hdt hj
  have hsum (x : ℝ) : (∑ _ : Fin 4, x/4) = x := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  unfold duration Duration.total
  constructor
  · rw [← hsum (lower J a R l j)]
    exact Finset.sum_le_sum fun r _ => (he r).1
  · rw [← hsum (upper J C a R u j)]
    exact Finset.sum_le_sum fun r _ => (he r).2

/-- Local time bounds on the trial table give global bounds for the
chronologically flattened steps, with no duplicated time at a join. -/
theorem step_bound_of_trial {τ σ : ℕ → ℝ} (ha : 1 < a) (hR : 0 < R)
    (hτ : ∀ s t : Trial.Node N w, Trial.Step s t → τ (Trial.stamp s) ∈ Icc l u)
    (hσ : ∀ s t : Trial.Node N w, Trial.Step s t → σ (Trial.stamp s) = R*a^(Trial.gen s)) :
    ∀ m, m < 4*N → ∀ k, k < Trial.length w m →
      τ (Trial.offset w m + k) / σ (Trial.offset w m + k) ∈
        Icc (l / (R*a^(m/4))) (u / (R*a^(m/4))) := by
  apply step_bound ha hR
  · intro m hm k hk
    exact hτ (Trial.node hm hk.le) (Trial.node hm (show k+1 ≤ Trial.length w m from hk))
      ⟨rfl, rfl⟩
  · intro m hm k hk
    exact hσ (Trial.node hm hk.le) (Trial.node hm (show k+1 ≤ Trial.length w m from hk))
      ⟨rfl, rfl⟩

/-- One subsequence of actual physical clocks suffices for the two offsets,
all four edges of every fixed generation and the limiting terminal time.
The lower bounds on the edge lengths persist as well. -/
theorem extract [Growth] [Speed a] {B G : ℕ → ℝ} {bmax gmax : ℝ}
    (hB : ∀ N, B N ∈ Icc 0 bmax) (hG : ∀ N, G N ∈ Icc 0 gmax)
    (hJ : 1 ≤ J) (ha : 1 < a) (hR : 0 < R) (hl : 0 < l) (hlu : l ≤ u)
    (hw : ∀ m, w m ∈ Icc (Waiting.base J m) (Waiting.base J m + C))
    (hdt : ∀ N m, m < 4*N → ∀ k, k < Trial.length w m →
      dt N (Trial.offset w m + k) ∈ Icc (l / (R*a^(m/4))) (u / (R*a^(m/4)))) :
    ∃ (φ : ℕ → ℕ) (b g : ℝ) (v : ℕ → Fin 4 → ℝ), StrictMono φ ∧
      b ∈ Icc 0 bmax ∧ g ∈ Icc 0 gmax ∧
      Tendsto (B ∘ φ) atTop (𝓝 b) ∧ Tendsto (G ∘ φ) atTop (𝓝 g) ∧
      (∀ j r, Tendsto (fun n => edge w dt (φ n) j r) atTop (𝓝 (v j r))) ∧
      (∀ j r, v j r ∈ Icc (lower J a R l j / 4) (upper J C a R u j / 4)) ∧
      (∀ j, Tendsto (fun n => duration w dt (φ n) j) atTop (𝓝 (Duration.total v j))) ∧
      (∀ j, Duration.total v j ∈ Icc (lower J a R l j) (upper J C a R u j)) ∧
      Summable (Duration.total v) ∧ 0 < (∑' j, Duration.total v j) ∧
      Tendsto (fun n => elapsed (dt (φ n)) (Trial.offset w (4*(φ n)))) atTop
        (𝓝 (∑' j, Duration.total v j)) := by
  have he (N j : ℕ) (r : Fin 4) : 0 ≤ edge w dt N j r := by
    by_cases hj : j < N
    · exact (div_nonneg (lower_pos hJ ha hR hl j).le (by norm_num)).trans
        (edge_bounds (dt := dt) hJ ha hR hl hlu hw (hdt N) hj r).1
    · simp [edge,hj]
  obtain ⟨φ,b,g,v,hφ,hb,hg,hb',hg',hv,_,hv',hvlim,hs,ht⟩ :=
    Duration.extract_edges hB hG (lower_pos hJ ha hR hl) (upper_summable hJ ha C R u)
      he (fun N _ hj => bounds (dt := dt) hJ ha hR hl hlu hw (hdt N) hj)
      (fun _ _ hj => duration_zero hj)
  refine ⟨φ,b,g,v,hφ,hb,hg,hb',hg',hv,?_,hv',hvlim,hs,
    Duration.tsum_pos (fun j => (lower_pos hJ ha hR hl j).trans_le (hvlim j).1) hs,?_⟩
  · intro j r
    refine isClosed_Icc.mem_of_tendsto (hv j r) ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop j)] with n hn
    exact edge_bounds (dt := dt) hJ ha hR hl hlu hw (hdt (φ n)) hn r
  · exact Tendsto.congr (fun n => start_eq w dt (le_refl (φ n))) ht

open Terminal.Approximation (edgeStart)

/-- The elapsed time at a particular mark agrees with the partial sum of
the edge durations. -/
theorem edgeStart_eq (w : ℕ → ℕ) (dt : ℕ → ℕ → ℝ) (hj : j < N) (r : Fin 4) :
    edgeStart (duration w dt N) (edge w dt N) j r =
      elapsed (dt N) (Trial.offset w (4*j+r.val)) := by
  rw [edgeStart, start_eq w dt hj.le, elapsed_edges]
  congr 1
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hi).2)
  · exact fun _ _ _ _ h => Fin.ext h
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    exact ⟨⟨k,hk'.trans r.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hk'⟩,
      rfl⟩
  · intro i _
    rw [edge, ite_eq_left hj]

theorem edgeEnd_eq (w : ℕ → ℕ) (dt : ℕ → ℕ → ℝ) (hj : j < N) (r : Fin 4) :
    edgeStart (duration w dt N) (edge w dt N) j r + edge w dt N j r =
      elapsed (dt N) (Trial.offset w (4*j+r.val+1)) := by
  rw [edgeStart_eq w dt hj, elapsed_next, edge, ite_eq_left hj]

/-- The whole closed edge is covered by its own short arcs. A shared
endpoint can be approached using the estimates from either side. -/
theorem step_cover_edge {t : ℝ} {r : Fin 4} (hj : j < N)
    (ht : t ∈ Icc (edgeStart (duration w dt N) (edge w dt N) j r)
      (edgeStart (duration w dt N) (edge w dt N) j r + edge w dt N j r)) :
    ∃ s u : Trial.Node N w, Trial.Step s u ∧ Trial.edge s = 4*j + r.val ∧
      t ∈ Icc (elapsed (dt N) (Trial.stamp s)) (elapsed (dt N) (Trial.stamp u)) := by
  rw [edgeEnd_eq w dt hj r, edgeStart_eq w dt hj r] at ht
  let m := 4*j + r.val
  have hm : m < 4*N := by unfold m; omega
  obtain ⟨k,hk,hk',hh⟩ := covered (f := elapsed (dt N))
    (Trial.offset_strictMono w (Nat.lt_succ_self m)) ht
  rw [Trial.offset_succ] at hk'
  have hi : k - Trial.offset w m < Trial.length w m := by omega
  let s := Trial.node hm hi.le
  let u := Trial.node hm (show k - Trial.offset w m + 1 ≤ Trial.length w m from hi)
  have hs : Trial.Step s u := ⟨rfl, rfl⟩
  have he : Trial.stamp s = k := Nat.add_sub_of_le hk
  exact ⟨s,u,hs,rfl, by rwa [hs.stamp_eq,he]⟩

end Kirchhoff.Clock
