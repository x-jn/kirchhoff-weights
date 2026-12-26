module

public import Kirchhoff.Slow.EndpointInverse
public import Kirchhoff.Slow.Matching

@[expose] public section

/-!
# Sampling a variational equation at successive block starts

The two ends may have different numbers of elementary returns in a
period. Propagation inside a block turns a homogeneous solution on the
retained marks into a solution at every return. At fixed detuning, the
two limits at every phase imply uniform bounds on the block lengths and
on all elementary derivatives. Neither bound must persist as the
detuning goes to zero.
-/

noncomputable section

namespace Kirchhoff.Slow.Endpoint

open Filter Matching
open scoped Topology

/-- Product in increasing elementary time, acting on the left. -/
def grouped (s : Partition) (A : ℤ → Matrix₄) (k : ℤ) : Matrix₄ :=
  product (fun i ↦ A (s.start k + i)) (s.length k)

variable {s : Partition} {A L R : ℤ → Matrix₄} {p q N : ℕ} {C : ℝ}

/-- Taking a block limit uses only finitely many fixed phases. -/
theorem group_limit {l : Filter ℤ}
    (hlen : ∀ᶠ k in l, s.length k = q)
    (hA : ∀ i : ℤ, Tendsto (fun k ↦ A (s.start k + i)) l (𝓝 (R i))) :
    Tendsto (grouped s A) l (𝓝 (product R q)) := by
  have hp (n : ℕ) : Tendsto (fun k ↦ product (fun i ↦ A (s.start k + i)) n)
      l (𝓝 (product R n)) := by
    induction n with
    | zero => exact tendsto_const_nhds
    | succ n ih =>
      have hc : Continuous (fun x : Matrix₄ × Matrix₄ ↦ x.1 ∘L x.2) :=
        continuous_fst.clm_comp continuous_snd
      exact hc.continuousAt.tendsto.comp ((hA n).prodMk_nhds ih)
  exact (hp q).congr' (hlen.mono fun k hk ↦ by simp only [grouped, hk])


/-- Pointwise convergence at the two ends supplies both uniform bounds
needed to reconstruct the intermediate values. -/
theorem group_bounded
    (hl : ∀ᶠ k in atBot, s.length k = p)
    (hr : ∀ᶠ k in atTop, s.length k = q)
    (hL : ∀ i : ℤ, Tendsto (fun k ↦ A (s.start k + i)) atBot (𝓝 (L i)))
    (hR : ∀ i : ℤ, Tendsto (fun k ↦ A (s.start k + i)) atTop (𝓝 (R i))) :
    (∃ N : ℕ, ∀ k, s.length k ≤ N) ∧ (∃ C : ℝ, ∀ i, ‖A i‖ ≤ C) := by
  have hs : IsBoundedUnder (· ≤ ·) cofinite s.length := by
    refine ⟨max p q, ?_⟩
    rw [eventually_map, Int.cofinite_eq, eventually_sup]
    exact ⟨hl.mono fun _ hk ↦ hk.le.trans (le_max_left _ _),
      hr.mono fun _ hk ↦ hk.le.trans (le_max_right _ _)⟩
  obtain ⟨n,hn⟩ := hs.bddAbove_range_of_cofinite
  have hn' (k : ℤ) : s.length k ≤ n := hn ⟨k,rfl⟩
  refine ⟨⟨n,hn'⟩,?_⟩
  have hb (i : ℤ) : ∃ c : ℝ, ∀ k, ‖A (s.start k + i)‖ ≤ c := by
    have h : IsBoundedUnder (· ≤ ·) cofinite (fun k ↦ ‖A (s.start k + i)‖) := by
      refine ⟨max (‖L i‖ + 1) (‖R i‖ + 1), ?_⟩
      rw [eventually_map, Int.cofinite_eq, eventually_sup]
      constructor
      · filter_upwards [(hL i).norm.eventually (gt_mem_nhds (lt_add_one ‖L i‖))] with k hk
        exact (le_of_lt hk).trans (le_max_left _ _)
      · filter_upwards [(hR i).norm.eventually (gt_mem_nhds (lt_add_one ‖R i‖))] with k hk
        exact (le_of_lt hk).trans (le_max_right _ _)
    obtain ⟨c,hc⟩ := h.bddAbove_range_of_cofinite
    exact ⟨c, fun k ↦ hc ⟨k,rfl⟩⟩
  choose c hc using hb
  obtain ⟨C,hC⟩ := (Set.finite_range (fun j : Fin n ↦ c j.val)).bddAbove
  refine ⟨C, fun i ↦ ?_⟩
  have hi := hc (s.offset i) (s.block i)
  rw [s.at_offset] at hi
  exact hi.trans (hC ⟨⟨_, (s.offset_lt i).trans_le (hn' _)⟩, rfl⟩)


/-- Glue finite pieces by using the value from the block beginning
at each shared endpoint. -/
def pieces (s : Partition) (f : ℤ → ℕ → Phase) (i : ℤ) : Phase :=
  f (s.block i) (s.offset i)

theorem pieces_start (s : Partition) (f : ℤ → ℕ → Phase) (k : ℤ) :
    pieces s f (s.start k) = f k 0 := by
  have hp := s.position k (s.length_pos k)
  simp only [Nat.cast_zero, add_zero] at hp
  rw [pieces, hp.1, hp.2]

theorem pieces_at {f : ℤ → ℕ → Phase}
    (he : ∀ k, f k (s.length k) = f (k + 1) 0) (k : ℤ) {n : ℕ} (hn : n ≤ s.length k) :
    pieces s f (s.start k + n) = f k n := by
  rcases hn.eq_or_lt with h | h
  · rw [h, s.at_end, pieces_start, he]
  · rw [pieces, (s.position k h).1, (s.position k h).2]

theorem pieces_step {f : ℤ → ℕ → Phase} (he : ∀ k, f k (s.length k) = f (k + 1) 0)
    (i : ℤ) : pieces s f (i + 1) = f (s.block i) (s.offset i + 1) := by
  have hp := pieces_at he (s.block i) (n := s.offset i + 1) (s.offset_lt i)
  rwa [Nat.cast_succ, ← add_assoc, s.at_offset] at hp

theorem product_le {A : ℤ → Matrix₄} (hA : ∀ i, ‖A i‖ ≤ C)
    (n : ℕ) (v : Phase) : ‖product A n v‖ ≤ C ^ n * ‖v‖ := by
  have hC := (norm_nonneg _).trans (hA 0)
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [product, ContinuousLinearMap.comp_apply, pow_succ', mul_assoc]
    exact ((A n).le_of_opNorm_le (hA _) _).trans (mul_le_mul_of_nonneg_left ih hC)


/-- A bounded solution on the sampled section would extend to a bounded
solution at all elementary marks. No inverse step is needed. -/
theorem NoKernel.group (hk : NoKernel A) (hs : ∀ k, s.length k ≤ N)
    (hA : ∀ i, ‖A i‖ ≤ C) : NoKernel (grouped s A) := by
  rintro z ⟨D,hD⟩ hz
  let f (k : ℤ) (n : ℕ) := product (fun i ↦ A (s.start k + i)) n (z k)
  have he (k : ℤ) : f k (s.length k) = f (k + 1) 0 := (hz k).symm
  have hb (i : ℤ) : ‖pieces s f i‖ ≤ (max 1 C) ^ N * D := by
    have ha (j : ℤ) : ‖A (s.start (s.block i) + j)‖ ≤ max 1 C :=
      (hA _).trans (le_max_right _ _)
    refine (product_le ha (s.offset i) (z (s.block i))).trans ?_
    have hn := (s.offset_lt i).le.trans (hs _)
    exact mul_le_mul (pow_le_pow_right₀ (le_max_left _ _) hn) (hD _)
      (norm_nonneg _) (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  have hstep (i : ℤ) : pieces s f (i + 1) = A i (pieces s f i) := by
    rw [pieces_step he]
    simp only [pieces, f, product, ContinuousLinearMap.comp_apply, s.at_offset]
  have hzero := hk _ ⟨_, hb⟩ hstep
  funext k
  have hv := congrFun hzero (s.start k)
  rw [pieces_start] at hv
  exact hv

theorem NoKernel.group_of_limits (hk : NoKernel A)
    (hl : ∀ᶠ k in atBot, s.length k = p)
    (hr : ∀ᶠ k in atTop, s.length k = q)
    (hL : ∀ i : ℤ, Tendsto (fun k ↦ A (s.start k + i)) atBot (𝓝 (L i)))
    (hR : ∀ i : ℤ, Tendsto (fun k ↦ A (s.start k + i)) atTop (𝓝 (R i))) :
    NoKernel (grouped s A) := by
  obtain ⟨⟨_,hN⟩,⟨_,hC⟩⟩ := group_bounded hl hr hL hR
  exact hk.group hN hC

/-- Invert the sampled variational equation when the two limiting return
products have hyperbolic splittings. -/
theorem NoKernel.group_inverse (hk : NoKernel A)
    (hl : ∀ᶠ k in atBot, s.length k = p)
    (hr : ∀ᶠ k in atTop, s.length k = q)
    (hL : ∀ i : ℤ, Tendsto (fun k ↦ A (s.start k + i)) atBot (𝓝 (L i)))
    (hR : ∀ i : ℤ, Tendsto (fun k ↦ A (s.start k + i)) atTop (𝓝 (R i)))
    (sl : Split (product L p)) (sr : Split (product R q)) :
    ∃ K : ℝ, 0 < K ∧ Bilateral.HasInverse (grouped s A) (fun _ ↦ 1) K :=
  (hk.group_of_limits hl hr hL hR).hasInverse (group_limit hl hL) sl (group_limit hr hR) sr

end Kirchhoff.Slow.Endpoint
