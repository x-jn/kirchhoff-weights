module

public import Weights.ClusterDuhamel
public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section

/-!
# Construction of the finite-history evolution

A continuous operator-valued coefficient on a compact interval has a
linear flow. Picard--Lindelöf on short intervals and repeated bisection
give existence for arbitrary transfer size. Adjacent arcs may have
different kernels at their common node.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set Real Metric Filter
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Existence

/-- A right-differentiable solution on a single closed interval. -/
def Follows (A : ℝ → E →L[ℝ] E) (u v : ℝ) (x : ℝ → E) : Prop :=
  ContinuousOn x (Icc u v) ∧
    ∀ t ∈ Ico u v, HasDerivWithinAt x (A t (x t)) (Ici t) t

variable {A : ℝ → E →L[ℝ] E} {u v m C : ℝ}

private theorem paste {x y : ℝ → E}
    (hu : u ≤ m) (hv : m ≤ v) (hx : Follows A u m x) (hy : Follows A m v y)
    (hm : x m = y m) :
    ∃ f, f u = x u ∧ Follows A u v f := by
  let f := fun t => if t < m then x t else y t
  have left (t : ℝ) (ht : t ≤ m) : f t = x t := by
    rcases ht.eq_or_lt with rfl | h
    · simpa [f] using hm.symm
    simp [f, h]
  have right (t : ℝ) (ht : m ≤ t) : f t = y t := by simp [f, not_lt.mpr ht]
  refine ⟨f, left u hu, ?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hu hv]
    exact (hx.1.congr fun t ht => left t ht.2).union_of_isClosed
      (hy.1.congr fun t ht => right t ht.1) isClosed_Icc isClosed_Icc
  intro t ht
  rcases lt_or_ge t m with hl | hr
  · rw [left t hl.le]
    apply (hx.2 t ⟨ht.1, hl⟩).congr_of_eventuallyEq _ (left t hl.le)
    filter_upwards [Icc_mem_nhdsGE hl] with r hr using left r hr.2
  rw [right t hr]
  apply (hy.2 t ⟨hr, ht.2⟩).congr_of_eventuallyEq _ (right t hr)
  filter_upwards [self_mem_nhdsWithin] with r h using right r (hr.trans h)

variable [CompleteSpace E]

private theorem short_existence
    (huv : u ≤ v) (hA : ContinuousOn A (Icc u v))
    (hC : 0 ≤ C) (hbound : ∀ t ∈ Icc u v, ‖A t‖ ≤ C)
    (hsmall : 2 * C * (v-u) ≤ 1) (z : E) :
    ∃ f, f u = z ∧ Follows A u v f := by
  let t₀ : Icc u v := ⟨u, le_rfl, huv⟩
  let C₀ : ℝ≥0 := ⟨C, hC⟩
  let L : ℝ≥0 := ⟨2 * C * ‖z‖, by positivity⟩
  have hpl : IsPicardLindelof (fun t x => A t x) t₀ z ‖z‖₊ 0 L C₀ := by
    constructor
    · intro t ht
      exact ((A t).lipschitzWith.weaken (show ‖A t‖₊ ≤ C₀ from hbound t ht)).lipschitzOnWith
    · intro x _
      exact hA.clm_apply continuousOn_const
    · intro t ht x hx
      have hx' : ‖x - z‖ ≤ ‖z‖ := by
        simpa only [mem_closedBall, dist_eq_norm, coe_nnNorm] using hx
      have hx'' : ‖x‖ ≤ 2 * ‖z‖ := by linarith [norm_le_norm_sub_add x z]
      exact ((A t).le_opNorm x).trans ((mul_le_mul (hbound t ht) hx'' (norm_nonneg _) hC).trans
        (le_of_eq (show C * (2 * ‖z‖) = 2 * C * ‖z‖ by ring)))
    · change 2 * C * ‖z‖ * max (v-u) (u-u) ≤ ‖z‖ - (0:ℝ)
      rw [sub_self, max_eq_left (sub_nonneg.mpr huv), sub_zero]
      linarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg z)]
  obtain ⟨f, hf, hd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨f, hf, HasDerivWithinAt.continuousOn hd, ?_⟩
  intro t ht
  apply (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
  exact mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)

private theorem bisect_existence (k : ℕ)
    (huv : u ≤ v) (hA : ContinuousOn A (Icc u v))
    (hC : 0 ≤ C) (hbound : ∀ t ∈ Icc u v, ‖A t‖ ≤ C)
    (hsize : 2 * C * (v-u) ≤ 2^k) (z : E) :
    ∃ f, f u = z ∧ Follows A u v f := by
  induction k generalizing u v z with
  | zero =>
    rw [pow_zero] at hsize
    exact short_existence huv hA hC hbound hsize z
  | succ k ih =>
    let m := (u+v)/2
    have hleft : u ≤ m := by unfold m; linarith
    have hright : m ≤ v := by unfold m; linarith
    rw [pow_succ] at hsize
    have h₁ : Icc u m ⊆ Icc u v := Icc_subset_Icc_right hright
    have h₂ : Icc m v ⊆ Icc u v := Icc_subset_Icc_left hleft
    obtain ⟨x, hx, hdx⟩ := ih hleft (hA.mono h₁) (fun t ht => hbound t (h₁ ht))
      (by unfold m; linarith) z
    obtain ⟨y, hy, hdy⟩ := ih hright (hA.mono h₂) (fun t ht => hbound t (h₂ ht))
      (by unfold m; linarith) (x m)
    obtain ⟨f, hf, hdf⟩ := paste hleft hright hdx hdy hy.symm
    exact ⟨f, hf.trans hx, hdf⟩

/-- Existence on an arbitrary forward compact interval. -/
theorem exists_follows (huv : u ≤ v) (hA : ContinuousOn A (Icc u v)) (z : E) :
    ∃ f, f u = z ∧ Follows A u v f := by
  obtain ⟨C, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hC := (norm_nonneg _).trans (hb u ⟨le_rfl, huv⟩)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * C * (v-u)) one_lt_two
  exact bisect_existence k huv hA hC hb hk.le z

end Existence

section History

variable {K : Kernel E} {X Y : Trace E} {ω : Param} {z : E} {n : ℕ}

/-- Continuity is required separately on each arc. -/
def Regular (K : Kernel E) : Prop := ∀ i, ContinuousOn (K i) (Icc 0 1)

theorem Regular.exists_controls (hK : Regular K) :
    ∃ a, ∀ n, Controls n K a := by
  choose a ha using fun i =>
    isCompact_Icc.exists_bound_of_continuousOn (E := Family E) (f := K i) (hK i)
  exact ⟨a, fun _ i _ t ht => ha i t (Ico_subset_Icc_self ht)⟩

theorem Solves.unique (hx : Solves n K ω z X) (hy : Solves n K ω z Y)
    (hK : Regular K) :
    (∀ i < n, ∀ t ∈ Icc (0:ℝ) 1, X i t = Y i t) ∧ X n 0 = Y n 0 := by
  obtain ⟨a, ha⟩ := hK.exists_controls
  have hd : Controls n (K - K) (fun _ => 0) := by
    intro i hi t ht
    rw [sub_self]
    exact (@norm_zero (Family E) _).le
  have hz : ‖z - z‖ ≤ 0 := by simp
  have hu := hx.coefficient hy (ha n) (ha n) hd le_rfl le_rfl hz
  simpa [Within, cost, sub_eq_zero] using hu

variable [CompleteSpace E]

def evolve {A : ℝ → Family E} (hA : ContinuousOn A (Icc 0 1))
    (ω : Param) (z : E) : ℝ → E :=
  Classical.choose (exists_follows zero_le_one (hA.clm_apply (continuousOn_const (c := ω))) z)

theorem evolve_spec {A : ℝ → Family E} (hA : ContinuousOn A (Icc 0 1))
    (ω : Param) (z : E) :
    evolve hA ω z 0 = z ∧ Follows (fun t => A t ω) 0 1 (evolve hA ω z) :=
  Classical.choose_spec (exists_follows zero_le_one (hA.clm_apply (continuousOn_const (c := ω))) z)

/-- Apply the one-step transfers chronologically. -/
def node (hK : Regular K) (ω : Param) (z : E) : ℕ → E
  | 0 => z
  | i+1 => evolve (hK i) ω (node hK ω z i) 1

def history (hK : Regular K) (ω : Param) (z : E) : Trace E :=
  fun i => evolve (hK i) ω (node hK ω z i)

@[simp] theorem history_zero (hK : Regular K) (ω : Param) (z : E) (i : ℕ) :
    history hK ω z i 0 = node hK ω z i :=
  (evolve_spec (hK i) ω _).1

theorem history_solves (hK : Regular K) (ω : Param) (z : E) (n : ℕ) :
    Solves n K ω z (history hK ω z) where
  cont i _ := (evolve_spec (hK i) ω _).2.1
  join i _ := by rw [history_zero, node]; rfl
  init := by rw [history_zero, node]
  ode i _ t ht := (evolve_spec (hK i) ω _).2.2 t ht

/-- Reconstructed deviation of a spectral frequency from its centre. -/
def deviation (hK : Regular K) (ω σ : Param) (z : E) (n : ℕ) : E :=
  node hK ω z n - node hK σ z n

@[simp] theorem deviation_zero (hK : Regular K) (ω σ : Param) (z : E) :
    deviation hK ω σ z 0 = 0 := by simp [deviation, node]

@[simp] theorem deviation_centre (hK : Regular K) (σ : Param) (z : E) (n : ℕ) :
    deviation hK σ σ z n = 0 := by simp [deviation]

end History

end Kirchhoff.Weights.Cluster
