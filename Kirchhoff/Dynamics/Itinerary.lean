module

public import Kirchhoff.Dynamics.Mixed
public import Kirchhoff.Dynamics.WordPath
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section

/-!
# Bilateral itineraries in mixed coordinates

The fixed point argument only needs completeness of the single-coordinate
space. Its geometric bound is uniform in the family index. Each section
edge writes the first component at its source and the second at its target.
Dependence on nearest neighbours then gives exponential locality.
-/

open Filter Topology

namespace Kirchhoff.Itinerary

section FixedPoint

variable {ι E : Type*} [NormedAddCommGroup E] {R γ : ℝ}

/-- Uniform closed box of vector-valued entries. -/
def InBox (R : ℝ) (x : ι → E) : Prop := ∀ i, ‖x i‖ ≤ R

theorem InBox.dist_le {x y : ι → E} (hx : InBox R x) (hy : InBox R y) (i : ι) :
    dist (x i) (y i) ≤ 2 * R := by
  rw [two_mul]
  exact (dist_le_norm_add_norm ..).trans (add_le_add (hx i) (hy i))

theorem geometric_bound_tendsto (hγ : 0 ≤ γ) (hγ₁ : γ < 1) (R : ℝ) :
    Tendsto (fun k : ℕ => 2 * R * γ ^ k) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ hγ₁).const_mul (2 * R)

/-- The sup contraction principle on a closed box of families. No summability,
periodicity, or decay is imposed on either tail. -/
theorem existsUnique_box_fixedPoint [CompleteSpace E] (T : (ι → E) → ι → E)
    (hR : 0 ≤ R) (hγ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hT : ∀ x, InBox R x → InBox R (T x))
    (hLip : ∀ x y, InBox R x → InBox R y → ∀ C : ℝ,
      (∀ i, dist (x i) (y i) ≤ C) → ∀ i, dist (T x i) (T y i) ≤ γ * C) :
    ∃! z, InBox R z ∧ T z = z := by
  have hiter (x : ι → E) (hx : InBox R x) (k : ℕ) : InBox R (T^[k] x) := by
    induction k with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact hT _ ih
  have hstart : InBox R (0 : ι → E) := fun _ => by simpa using hR
  have hzero (k : ℕ) : InBox R (T^[k] 0) := hiter 0 hstart k
  have hdiam (x y : ι → E) (hx : InBox R x) (hy : InBox R y) (k : ℕ) :
      ∀ i, dist (T^[k] x i) (T^[k] y i) ≤ 2 * R * γ ^ k := by
    induction k with
    | zero => simpa using hx.dist_le hy
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        pow_succ, ← mul_assoc, mul_comm _ γ]
      exact hLip _ _ (hiter _ hx _) (hiter _ hy _) _ ih
  have hlim := geometric_bound_tendsto hγ hγ₁ R
  have hex (i : ι) : ∃ z, Tendsto (fun k : ℕ => T^[k] 0 i) atTop (𝓝 z) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    refine ⟨k, ?_⟩
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Function.iterate_add_apply]
    exact (hdiam _ _ (hzero m) hstart k i).trans_lt hk
  choose z hz using hex
  have hbox : InBox R z := fun i => by
    rw [← dist_zero_right]
    apply le_of_tendsto' ((hz i).dist tendsto_const_nhds)
    intro k
    simpa using hzero k i
  have herr (k : ℕ) (i : ι) : dist (z i) (T^[k] 0 i) ≤ 2 * R * γ ^ k := by
    apply le_of_tendsto' (((hz i).comp (tendsto_add_atTop_nat k)).dist tendsto_const_nhds)
    intro m
    simp only [Function.comp_apply, add_comm m k, Function.iterate_add_apply]
    exact hdiam _ _ (hzero m) hstart k i
  refine ⟨z, ⟨hbox, ?_⟩, ?_⟩
  · funext i
    apply dist_le_zero.mp
    have hlim' : Tendsto (fun k : ℕ => γ * (2 * R * γ ^ k)) atTop (𝓝 0) := by
      simpa using hlim.const_mul γ
    apply le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist ((hz i).comp
      (tendsto_add_atTop_nat 1))) hlim'
    intro k
    simp only [Function.comp_apply, Function.iterate_succ_apply']
    exact hLip _ _ hbox (hzero k) _ (herr k) i
  · rintro y ⟨hy, hfix⟩
    funext i
    apply dist_le_zero.mp
    apply le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist (hz i)) hlim
    intro k
    have heq : T^[k] y = y := Function.IsFixedPt.iterate hfix k
    simpa only [heq] using hdiam _ _ hy hstart k i

end FixedPoint

abbrev Point := ℝ × ℝ

/-- One edge of the row-wise certificate. `s` scales the first residual. -/
structure Valid (R γ : ℝ) (G : Point → Point) (s : ℝ) : Prop where
  radius : 0 < R
  rate_nonneg : 0 ≤ γ
  rate_lt : γ < 1
  scale_ne_zero : s ≠ 0
  inside : ∀ z z', ‖z‖ ≤ R → ‖z'‖ ≤ R → ‖Mixed.update G s z z'‖ < R
  lipschitz : ∀ z z' w w', ‖z‖ ≤ R → ‖z'‖ ≤ R → ‖w‖ ≤ R → ‖w'‖ ≤ R →
    dist (Mixed.update G s z z') (Mixed.update G s w w') ≤
      γ * max (dist z w) (dist z' w')

variable {R γ : ℝ}

/-- Transfer the derivative enclosures and rational row tests into one
metric certificate. -/
theorem valid_of_bounds {G : Point → Point} {l m b c d σ : ℝ}
    (h : Mixed.Bounds R γ l m b c d σ)
    (hG : Mixed.Encloses R l m b c d σ G)
    (he : Mixed.Centre R γ l b c d (G 0).1 (G 0).2) : Valid R γ G (σ / m) :=
  ⟨h.radius_pos, h.rate_nonneg, h.rate_lt, h.scale_ne_zero,
    h.inside hG he, h.lipschitz hG⟩

section Bilateral

variable {G H : ℤ → Point → Point} {s : ℤ → ℝ} {x y : ℤ → Point}

/-- The orbit equation uses the original section returns, with no rescaling. -/
def IsOrbit (R : ℝ) (G : ℤ → Point → Point) (x : ℤ → Point) : Prop :=
  InBox R x ∧ ∀ n, x (n + 1) = G n (x n)

noncomputable def row (G : ℤ → Point → Point) (s : ℤ → ℝ) (x : ℤ → Point) (n : ℤ) :
    Point := Mixed.update (G n) (s n) (x n) (x (n+1))

/-- Each scalar coordinate is written exactly once. -/
noncomputable def sweep (G : ℤ → Point → Point) (s : ℤ → ℝ) (x : ℤ → Point) (n : ℤ) :
    Point := ((row G s x n).1, (row G s x (n-1)).2)

theorem IsOrbit.row_eq (hx : IsOrbit R G x) (s : ℤ → ℝ) (n : ℤ) :
    row G s x n = ((x n).1, (x (n+1)).2) := by
  simp [row, Mixed.update, hx.2 n]

theorem fixed_iff_orbit (h : ∀ n, Valid R γ (G n) (s n)) :
    InBox R x ∧ sweep G s x = x ↔ IsOrbit R G x := by
  constructor
  · rintro ⟨hx, hfix⟩
    refine ⟨hx, fun n => ?_⟩
    have h₁ := congrArg Prod.fst (congrFun hfix n)
    have h₂ := congrArg Prod.snd (congrFun hfix (n+1))
    change (x n).1 + s n * ((x (n+1)).1 - (G n (x n)).1) = (x n).1 at h₁
    rw [add_eq_left, mul_eq_zero, or_iff_right (h n).scale_ne_zero, sub_eq_zero] at h₁
    change (row G s x (n + 1 - 1)).2 = (x (n+1)).2 at h₂
    rw [add_sub_cancel_right] at h₂
    exact Prod.ext h₁ h₂.symm
  · intro hx
    refine ⟨hx.1, ?_⟩
    funext n
    simp [sweep, hx.row_eq]

theorem sweep_inside (h : ∀ n, Valid R γ (G n) (s n)) (hx : InBox R x) (n : ℤ) :
    ‖sweep G s x n‖ < R := by
  have hu (j : ℤ) : ‖row G s x j‖ < R := (h j).inside _ _ (hx j) (hx (j+1))
  simp only [Prod.norm_def, max_lt_iff] at hu
  rw [Prod.norm_def, max_lt_iff]
  exact ⟨(hu n).1, (hu (n-1)).2⟩

theorem sweep_dist_le (h : ∀ n, Valid R γ (G n) (s n))
    (hx : InBox R x) (hy : InBox R y) (n : ℤ) {C : ℝ}
    (he : ∀ j, n - 1 ≤ j → j ≤ n → G j = H j)
    (hc : ∀ j, n - 1 ≤ j → j ≤ n + 1 → dist (x j) (y j) ≤ C) :
    dist (sweep G s x n) (sweep H s y n) ≤ γ * C := by
  have hu (j : ℤ) (hl : n - 1 ≤ j) (hr : j ≤ n) :
      dist (row G s x j) (row H s y j) ≤ γ * C := by
    unfold row
    rw [← he j hl hr]
    apply ((h j).lipschitz _ _ _ _ (hx j) (hx (j+1)) (hy j) (hy (j+1))).trans
    exact mul_le_mul_of_nonneg_left
      (max_le (hc j hl (by omega)) (hc (j+1) (by omega) (by omega))) (h j).rate_nonneg
  simp only [Prod.dist_eq, max_le_iff] at hu
  rw [Prod.dist_eq, max_le_iff]
  exact ⟨(hu n (by omega) le_rfl).1, (hu (n-1) le_rfl (by omega)).2⟩

theorem existsUnique_orbit (h : ∀ n, Valid R γ (G n) (s n)) :
    ∃! x, IsOrbit R G x := by
  apply (existsUnique_congr (fun _ => fixed_iff_orbit h)).mp
  apply existsUnique_box_fixedPoint _ (h 0).radius.le (h 0).rate_nonneg (h 0).rate_lt
  · exact fun _ hx n => (sweep_inside h hx n).le
  · intro x y hx hy C hc n
    exact sweep_dist_le h hx hy n (fun _ _ _ => rfl) (fun j _ _ => hc j)

theorem IsOrbit.sweep_eq (hx : IsOrbit R G x) (s : ℤ → ℝ) : sweep G s x = x := by
  funext n
  simp [sweep, hx.row_eq]

theorem IsOrbit.inside (hx : IsOrbit R G x)
    (h : ∀ n, Valid R γ (G n) (s n)) (n : ℤ) : ‖x n‖ < R := by
  simpa only [hx.sweep_eq] using sweep_inside h hx.1 n

/-- Equality of the 2d edge maps in a window gives the exact geometric
bound at its centre. This compares the fixed points directly. -/
theorem IsOrbit.locality (hx : IsOrbit R G x) (hy : IsOrbit R H y)
    (h : ∀ n, Valid R γ (G n) (s n)) (n : ℤ) (d : ℕ)
    (he : ∀ j, n - d ≤ j → j < n + d → G j = H j) :
    dist (x n) (y n) ≤ 2 * R * γ ^ d := by
  induction d generalizing n with
  | zero => simpa using hx.1.dist_le hy.1 n
  | succ d ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ γ]
    rw [← hx.sweep_eq s, ← hy.sweep_eq s]
    apply sweep_dist_le h hx.1 hy.1 n
    · exact fun j hj hj' => he j (by omega) (by omega)
    · intro j hj hj'
      exact ih j (fun m hm hm' => he m (by omega) (by omega))

theorem IsOrbit.shift (hx : IsOrbit R G x) (k : ℤ) :
    IsOrbit R (fun n => G (n+k)) (fun n => x (n+k)) := by
  refine ⟨fun n => hx.1 (n+k), ?_⟩
  intro n
  change x (n+1+k) = G (n+k) (x (n+k))
  rw [show n + 1 + k = n+k+1 by omega, hx.2]

theorem IsOrbit.periodic (hx : IsOrbit R G x)
    (h : ∀ n, Valid R γ (G n) (s n)) {k : ℤ} (hp : Function.Periodic G k) :
    Function.Periodic x k := by
  have hs := hx.shift k
  have hg : (fun n => G (n+k)) = G := funext hp
  rw [hg] at hs
  exact fun n => congrFun ((existsUnique_orbit h).unique hs hx) n

end Bilateral

section Graph

variable {G : Node → Node → Point → Point} {s : Node → Node → ℝ}
  {p q : ℤ → Node} {x y : ℤ → Point}

/-- Evaluate a table on the successive edges of a path. -/
def OnPath {α : Type*} (g : Node → Node → α) (p : ℤ → Node) (n : ℤ) : α :=
  g (p n) (p (n+1))

theorem path_valid (h : ∀ i j, Follows i j → Valid R γ (G i j) (s i j)) (hp : Path p) :
    ∀ n, Valid R γ (OnPath G p n) (OnPath s p n) :=
  fun n => h _ _ (hp n)

theorem existsUnique_path_orbit
    (h : ∀ i j, Follows i j → Valid R γ (G i j) (s i j)) (hp : Path p) :
    ∃! x, IsOrbit R (OnPath G p) x :=
  existsUnique_orbit (path_valid h hp)

/-- For the graph of 93 certified edges, every bi-infinite binary code
has a unique section orbit in the prescribed closed rectangles. -/
theorem existsUnique_word_orbit
    (h : ∀ i j, Follows i j → Valid R γ (G i j) (s i j)) (σ : ℤ → Word) :
    ∃! x, IsOrbit R (OnPath G (labels σ)) x :=
  existsUnique_path_orbit h (path_labels σ)

/-- Agreement of nodes on an inclusive interval suffices. Its interior
edges are exactly the ones needed in the locality estimate. -/
theorem IsOrbit.path_locality (hx : IsOrbit R (OnPath G p) x)
    (hy : IsOrbit R (OnPath G q) y)
    (h : ∀ i j, Follows i j → Valid R γ (G i j) (s i j)) (hp : Path p)
    (n : ℤ) (d : ℕ) (he : ∀ j : ℤ, n - d ≤ j → j ≤ n + d → p j = q j) :
    dist (x n) (y n) ≤ 2 * R * γ ^ d := by
  apply hx.locality hy (path_valid h hp)
  intro j hj hj'
  rw [OnPath, OnPath, he j hj hj'.le, he (j+1) (by omega) (by omega)]

theorem IsOrbit.path_shift (hx : IsOrbit R (OnPath G p) x) (k : ℤ) :
    IsOrbit R (OnPath G (fun n => p (n+k))) (fun n => x (n+k)) := by
  have he : OnPath G (fun n => p (n+k)) = (fun n => OnPath G p (n+k)) := by
    funext n
    simp only [OnPath, show n+1+k = n+k+1 by omega]
  rw [he]
  exact hx.shift k

theorem IsOrbit.path_periodic (hx : IsOrbit R (OnPath G p) x)
    (h : ∀ i j, Follows i j → Valid R γ (G i j) (s i j)) (hp : Path p)
    {k : ℤ} (hperiod : Function.Periodic p k) : Function.Periodic x k := by
  apply hx.periodic (path_valid h hp)
  intro n
  rw [OnPath, OnPath, hperiod n, show n+k+1 = n+1+k by omega, hperiod (n+1)]

/-- A periodic word code gives a periodic section orbit after the sum of
the lengths of one complete period of words. -/
theorem IsOrbit.word_periodic {σ : ℤ → Word} (hx : IsOrbit R (OnPath G (labels σ)) x)
    (h : ∀ i j, Follows i j → Valid R γ (G i j) (s i j))
    {k : ℤ} (hperiod : Function.Periodic σ k) : Function.Periodic x (start σ k) :=
  hx.path_periodic h (path_labels σ) (periodic_labels hperiod)

/-- Frame comparison within two aligned stretches of equal words,
at any elementary hit of the central word. -/
theorem IsOrbit.word_locality_between {σ τ : ℤ → Word}
    (hx : IsOrbit R (OnPath G (labels σ)) x) (hy : IsOrbit R (OnPath G (labels τ)) y)
    (h : ∀ i j, Follows i j → Valid R γ (G i j) (s i j))
    {k m : ℤ} {d ℓ : ℕ}
    (hrun : ∀ r : ℤ, -(d : ℤ) ≤ r → r ≤ d → σ (k+r) = τ (m+r))
    (hℓ : ℓ < (σ k).hits) :
    dist (x (start σ k + ℓ)) (y (start τ m + ℓ)) ≤ 2 * R * γ ^ d := by
  have he := hx.path_locality (hy.path_shift (start τ m - start σ k)) h (path_labels σ)
    (start σ k + ℓ) d (fun j hj hj' => by
      rw [show j + (start τ m - start σ k) = j - start σ k + start τ m by omega]
      exact labels_agree_between hrun hℓ j hj hj')
  rwa [show start σ k + ℓ + (start τ m - start σ k) = start τ m + ℓ by omega] at he

theorem IsOrbit.word_locality {σ : ℤ → Word} {P : Word}
    (hx : IsOrbit R (OnPath G (labels σ)) x)
    (hy : IsOrbit R (OnPath G (labels (fun _ => P))) y)
    (h : ∀ i j, Follows i j → Valid R γ (G i j) (s i j))
    {k : ℤ} {d ℓ : ℕ}
    (hrun : ∀ r : ℤ, k - d ≤ r → r ≤ k + d → σ r = P)
    (hℓ : ℓ < P.hits) : dist (x (start σ k + ℓ)) (y ℓ) ≤ 2 * R * γ ^ d := by
  simpa using hx.word_locality_between hy h (k := k) (m := 0) (d := d) (ℓ := ℓ)
    (fun r hr hr' => hrun _ (by omega) (by omega))
    (by rw [hrun k (by omega) (by omega)]; exact hℓ)

/-- A one-sided matching tail gives exponential tracking in hit count,
including the marked entry as depth zero. -/
theorem IsOrbit.right_tail (hx : IsOrbit R (OnPath G p) x)
    (hy : IsOrbit R (OnPath G q) y)
    (h : ∀ i j, Follows i j → Valid R γ (G i j) (s i j)) (hp : Path p)
    {k : ℤ} (he : ∀ j : ℤ, k ≤ j → p j = q j) (d : ℕ) :
    dist (x (k+d)) (y (k+d)) ≤ 2 * R * γ ^ d :=
  hx.path_locality hy h hp _ _ (fun j hj _ => he j (by omega))

theorem IsOrbit.left_tail (hx : IsOrbit R (OnPath G p) x)
    (hy : IsOrbit R (OnPath G q) y)
    (h : ∀ i j, Follows i j → Valid R γ (G i j) (s i j)) (hp : Path p)
    {k : ℤ} (he : ∀ j : ℤ, j ≤ k → p j = q j) (d : ℕ) :
    dist (x (k-d)) (y (k-d)) ≤ 2 * R * γ ^ d :=
  hx.path_locality hy h hp _ _ (fun j _ hj => he j (by omega))

theorem IsOrbit.tendsto_right (hx : IsOrbit R (OnPath G p) x)
    (hy : IsOrbit R (OnPath G q) y)
    (h : ∀ i j, Follows i j → Valid R γ (G i j) (s i j)) (hp : Path p)
    {k : ℤ} (he : ∀ j : ℤ, k ≤ j → p j = q j) :
    Tendsto (fun d : ℕ => dist (x (k+d)) (y (k+d))) atTop (𝓝 0) :=
  squeeze_zero (fun _ => dist_nonneg) (hx.right_tail hy h hp he)
    (geometric_bound_tendsto (h _ _ (hp k)).rate_nonneg (h _ _ (hp k)).rate_lt R)

theorem IsOrbit.tendsto_left (hx : IsOrbit R (OnPath G p) x)
    (hy : IsOrbit R (OnPath G q) y)
    (h : ∀ i j, Follows i j → Valid R γ (G i j) (s i j)) (hp : Path p)
    {k : ℤ} (he : ∀ j : ℤ, j ≤ k → p j = q j) :
    Tendsto (fun d : ℕ => dist (x (k-d)) (y (k-d))) atTop (𝓝 0) :=
  squeeze_zero (fun _ => dist_nonneg) (hx.left_tail hy h hp he)
    (geometric_bound_tendsto (h _ _ (hp k)).rate_nonneg (h _ _ (hp k)).rate_lt R)

/-- A splice tracks the two chosen periodic lifts on the corresponding tails.
Both lifts use the same marked word origin. The edge across the mark belongs
to the same graph as all other edges. -/
theorem periodic_splice
    (h : ∀ i j, Follows i j → Valid R γ (G i j) (s i j))
    {σ τ : ℤ → Word} {a b : ℤ} (hσ : Function.Periodic σ a) (hτ : Function.Periodic τ b) :
    ∃ u v z : ℤ → Point,
      IsOrbit R (OnPath G (labels σ)) u ∧ Function.Periodic u (start σ a) ∧
      IsOrbit R (OnPath G (labels τ)) v ∧ Function.Periodic v (start τ b) ∧
      IsOrbit R (OnPath G (splice (labels σ) (labels τ))) z ∧
      (∀ d : ℕ, dist (z (-1-d)) (u (-1-d)) ≤ 2 * R * γ ^ d) ∧
      (∀ d : ℕ, dist (z d) (v d) ≤ 2 * R * γ ^ d) := by
  obtain ⟨u, hu, _⟩ := existsUnique_word_orbit h σ
  obtain ⟨v, hv, _⟩ := existsUnique_word_orbit h τ
  obtain ⟨z, hz, _⟩ := existsUnique_path_orbit h (path_splice σ τ)
  refine ⟨u, v, z, hu, hu.word_periodic h hσ, hv, hv.word_periodic h hτ, hz, ?_, ?_⟩
  · exact hz.left_tail hu h (path_splice σ τ) (k := -1)
      (fun j hj => ite_eq_left (show j < 0 by omega))
  · simpa using hz.right_tail hv h (path_splice σ τ) (k := 0)
      (fun j hj => ite_eq_right (not_lt.mpr hj))

end Graph

end Kirchhoff.Itinerary
