module

public import Kirchhoff.Cascade.Resonance
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Algebra.Ring.Periodic

@[expose] public section

/-!
# Common physical periods at a join

The passive block is computed in the original phase coordinates. Dividing the
duration by a common frequency dilation leaves this matrix unchanged, even when
the two adjacent active systems contain different additional modes. Multiples
of a full period give ordinary matrix powers in chronological order.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Kirchhoff.Cascade.Hill

variable {c : ℝ → ℝ} {T S ρ a t : ℝ} {u : ℝ → ℝ × ℝ}

/-- Second-order form of the passive equation on the open arc. -/
theorem Solves.second_order (hu : Solves c T ρ u) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (deriv (fun s => (u s).1)) (-(ρ^2) * c t * (u t).1) t := by
  have hd := (hu.v' t ht).const_mul ρ
  refine (hd.congr_deriv (show ρ * (-ρ * c t * (u t).1) = -(ρ^2) * c t * (u t).1
    from by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using (hu.x' s hs).deriv

theorem Solves.restrict (hu : Solves c T ρ u) (hs : S ≤ T) : Solves c S ρ u :=
  ⟨hu.cont.mono (Icc_subset_Icc le_rfl hs),
    fun t ht => hu.x' t ⟨ht.1, ht.2.trans_le hs⟩,
    fun t ht => hu.v' t ⟨ht.1, ht.2.trans_le hs⟩⟩

theorem Solves.shift (hu : Solves c (T + S) ρ u) (hT : 0 ≤ T) :
    Solves (fun s => c (T + s)) S ρ (fun s => u (T + s)) := by
  have hmap : MapsTo (fun s => T + s) (Icc 0 S) (Icc 0 (T + S)) :=
    fun _ hs => ⟨add_nonneg hT hs.1, add_le_add_right hs.2 _⟩
  have hi (s : ℝ) (hs : s ∈ Ioo 0 S) : T + s ∈ Ioo 0 (T + S) :=
    ⟨add_pos_of_nonneg_of_pos hT hs.1, add_lt_add_right hs.2 _⟩
  exact ⟨hu.cont.comp (continuous_const.add continuous_id).continuousOn hmap,
    fun s hs => (hu.x' _ (hi s hs)).comp_const_add T s,
    fun s hs => (hu.v' _ (hi s hs)).comp_const_add T s⟩

private lemma dilate_maps (ha : 0 < a) :
    MapsTo (fun s => a * s) (Icc 0 (T / a)) (Icc 0 T) := by
  intro s hs
  exact ⟨mul_nonneg ha.le hs.1, by change a * s ≤ T; rw [mul_comm]; exact (le_div_iff₀ ha).mp hs.2⟩

theorem Solves.dilate (hu : Solves c T ρ u) (ha : 0 < a) :
    Solves (fun s => c (a * s)) (T / a) (a * ρ) (fun s => u (a * s)) := by
  have hi (s : ℝ) (hs : s ∈ Ioo 0 (T / a)) : a * s ∈ Ioo 0 T :=
    ⟨mul_pos ha hs.1, by rw [mul_comm]; exact (lt_div_iff₀ ha).mp hs.2⟩
  refine ⟨hu.cont.comp (continuous_const.mul continuous_id).continuousOn (dilate_maps ha), ?_, ?_⟩
  · intro s hs
    exact ((hu.x' _ (hi s hs)).comp s ((hasDerivAt_id' s).const_mul a)).congr_deriv
      (by ring)
  · intro s hs
    exact ((hu.v' _ (hi s hs)).comp s ((hasDerivAt_id' s).const_mul a)).congr_deriv
      (by ring)

/-- A pair in modal order, as a vector for left matrix multiplication. -/
def vec (p : ℝ × ℝ) : Fin 2 → ℝ := ![p.1, p.2]

private lemma matrix_ext {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ p : ℝ × ℝ, A.mulVec (vec p) = B.mulVec (vec p)) : A = B := by
  apply Matrix.mulVec_injective
  funext x
  have he : vec (x 0, x 1) = x := by funext i; fin_cases i <;> rfl
  simpa only [he] using h (x 0, x 1)

theorem transfer_apply (hc : ContinuousOn c (Icc 0 T)) (hT : 0 ≤ T) (ρ : ℝ) (p : ℝ × ℝ) :
    (transfer c T ρ).mulVec (vec p) = vec (column c ρ p T) := by
  simpa only [column_zero, vec] using (column_solves hc hT ρ p).transfer_mulVec hc hT

@[simp] theorem transfer_zero (c : ℝ → ℝ) (ρ : ℝ) : transfer c 0 ρ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transfer]

/-- Earlier maps appear on the right. -/
theorem transfer_add (hc : ContinuousOn c (Icc 0 (T + S))) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ρ : ℝ) :
    transfer c (T + S) ρ = transfer (fun s => c (T + s)) S ρ * transfer c T ρ := by
  have hi : T ≤ T + S := le_add_of_nonneg_right hS
  have hci := hc.mono (Icc_subset_Icc le_rfl hi)
  have hc' : ContinuousOn (fun s => c (T + s)) (Icc 0 S) := by
    refine hc.comp (continuous_const.add continuous_id).continuousOn ?_
    exact fun _ hs => ⟨add_nonneg hT hs.1, add_le_add_right hs.2 _⟩
  refine matrix_ext fun p => ?_
  let u := column c ρ p
  have hu : Solves c (T + S) ρ u := column_solves hc (hT.trans hi) ρ p
  have hl : (transfer c T ρ).mulVec (vec p) = vec (u T) := by
    simpa only [u, vec, column_zero] using (hu.restrict hi).transfer_mulVec hci hT
  rw [transfer_apply hc (hT.trans hi), ← Matrix.mulVec_mulVec, hl]
  simpa only [vec, add_zero] using ((hu.shift hT).transfer_mulVec hc' hS).symm

/-- Common dilation of the frequencies and the inverse dilation of the duration
preserve the matrix in the unscaled phase coordinates. -/
theorem transfer_dilate (hc : ContinuousOn c (Icc 0 T)) (hT : 0 ≤ T)
    (ha : 0 < a) (ρ : ℝ) :
    transfer (fun s => c (a * s)) (T / a) (a * ρ) = transfer c T ρ := by
  have hc' : ContinuousOn (fun s => c (a * s)) (Icc 0 (T / a)) :=
    hc.comp (continuous_const.mul continuous_id).continuousOn (dilate_maps ha)
  refine matrix_ext fun p => ?_
  rw [transfer_apply hc hT]
  simpa only [mul_zero, column_zero, mul_div_cancel₀ _ ha.ne', vec] using
    ((column_solves hc hT ρ p).dilate ha).transfer_mulVec hc' (div_nonneg hT ha.le)

/-- The reciprocal change of units, with new duration `a * T`. -/
theorem transfer_rescale (hc : ContinuousOn c (Icc 0 T)) (hT : 0 ≤ T)
    (ha : 0 < a) (ρ : ℝ) :
    transfer (fun t => c (t / a)) (a * T) (ρ / a) = transfer c T ρ := by
  simpa only [inv_inv, div_eq_mul_inv, mul_comm] using
    transfer_dilate hc hT (inv_pos.mpr ha) ρ

/-- A stay of `n` complete physical periods uses the power of a single matrix. -/
theorem transfer_periods (hc : Continuous c) (hp : Function.Periodic c T) (hT : 0 ≤ T)
    (ρ : ℝ) (n : ℕ) : transfer c (n * T) ρ = (transfer c T ρ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsh : (fun s => c (n * T + s)) = c := by
      funext s
      rw [add_comm, hp.nat_mul n]
    rw [Nat.cast_succ, add_mul, one_mul, transfer_add hc.continuousOn (by positivity) hT,
      hsh, ih, pow_succ']

end Kirchhoff.Cascade.Hill
