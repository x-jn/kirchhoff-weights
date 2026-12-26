module

public import Kirchhoff.Cascade.CutDecay
public import Kirchhoff.Cascade.GeometricTail
public import Kirchhoff.Cascade.MarkedFrames
public import Kirchhoff.Cascade.ProfileFlight

@[expose] public section

/-!
# Variational profiles of physical cut connections

Every node of a connection is stored in the source ordering of the
unmarked oscillators. At the central flight and on the entire right
tail the receiving chart is identified with this ordering by the frame
of the cut. The terminal marks use whole periods, with distance zero
at nodes zero and one.
-/

noncomputable section

open Filter BoundedContinuousFunction
open scoped ContDiff Topology

namespace Kirchhoff.Cascade.Cut

open Modal Modal.Mark UniformInverse

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}

/-- Slot set carried throughout the connection. -/
abbrev S (r : ι) := {i // i ≠ r}

/-- Physical section coordinates at each node in the common slot order. -/
def q (_b : Cut r k) (_p : Base ι) (x : ℤ →ᵇ Coords r) : ℤ → Space (S r) := x

/-- Return or central flight with the common parameters held fixed. -/
def F (b : Cut r k) (p : Base ι) (n : ℤ) (z : Space (S r)) : Space (S r) :=
  b.map (tag n) (p,z)

/-- Actual derivative in the independent phase coordinates. -/
def A (b : Cut r k) (p : Base ι) (x : ℤ →ᵇ Coords r) (n : ℤ) : Operator (S r) :=
  fderiv ℝ (b.F p n) (b.q p x n)

variable {b : Cut r k} {p : Base ι} {x : ℤ →ᵇ Coords r} {l u : Coords r}
  {C K μ ν η : ℝ}

theorem Fixed.map_smooth {j : Fin 3} (h : b.Fixed j p l) :
    ContDiffAt ℝ ∞ (fun z => b.map j (p,z)) l :=
  (b.smooth_map h.mem).comp l ((contDiffAt_const (c := p)).prodMk contDiffAt_id)

namespace Orbit

theorem F_smooth (h : b.Orbit p x) (n : ℤ) :
    ContDiffAt ℝ ∞ (b.F p n) (b.q p x n) :=
  (b.smooth_map (h.mem n)).comp (x n) ((contDiffAt_const (c := p)).prodMk contDiffAt_id)

theorem fderiv_map (h : b.Orbit p x) (n : ℤ) :
    fderiv ℝ (fun z => b.map (tag n) (p,z)) (x n) = b.matrix p x n :=
  (((b.smooth_map (h.mem n)).differentiableAt (by simp)).hasFDerivAt.comp
    (x n) (hasFDerivAt_prodMk_right p (x n))).fderiv

theorem A_eq_matrix (h : b.Orbit p x) : b.A p x = b.matrix p x := funext h.fderiv_map

theorem along (h : b.Orbit p x) (n : ℤ) :
    DifferentiableAt ℝ (b.F p n) (b.q p x n) ∧
    b.F p n (b.q p x n) = b.q p x (n+1) ∧
    b.A p x n = fderiv ℝ (b.F p n) (b.q p x n) :=
  ⟨(h.F_smooth n).differentiableAt (by simp), (h.step n).symm, rfl⟩

theorem trivialKernel (h : b.Orbit p x)
    (hi : Bilateral.HasInverse (b.matrix p x) (fun _ => 1) K) :
    TrivialKernel (b.A p x) := by
  rw [h.A_eq_matrix]
  intro v hv he i
  exact congrFun (hi.kernel v hv he) i

end Orbit

theorem Nominal.trivialKernel (h : b.Nominal p x l u) : TrivialKernel (b.A p x) := by
  obtain ⟨_, hi⟩ := h.inverse
  exact h.toOrbit.trivialKernel hi

theorem Continued.trivialKernel (h : b.Continued ν C K p x l u) :
    TrivialKernel (b.A p x) :=
  h.toOrbit.trivialKernel h.inverse

section Ordering

open Trial.ProfileFlight

theorem F_left (b : Cut r k) (p : Base ι) {n : ℤ} (hn : n < 0) :
    b.F p n = transform (Equiv.refl (S r)) (Equiv.refl (S r)) b.left p := by
  funext z
  rw [F, tag_left hn]
  rfl

theorem F_central (b : Cut r k) (p : Base ι) (d : S r ≃ S k)
    (hf : b.frame = (coordinates d).symm.toContinuousLinearEquiv) :
    b.F p 0 = transform (Equiv.refl (S r)) d b.fly p := by
  funext z
  change b.frame (b.fly.map (p,z)) = _
  rw [hf]
  rfl

theorem F_right (b : Cut r k) (p : Base ι) (d : S r ≃ S k)
    (hf : b.frame = (coordinates d).symm.toContinuousLinearEquiv)
    {n : ℤ} (hn : 0 < n) :
    b.F p n = transform d d b.right p := by
  funext z
  rw [F, tag_right hn]
  change b.frame (b.right.map (p, b.frame.symm z)) = _
  rw [hf]
  rfl

end Ordering

section Tails

private theorem decay_le {d : ℝ} (hd : 0 ≤ d) (hC : 0 ≤ C) (hμ : μ ≤ ν) :
    C * Real.exp (-ν * d) ≤ C * Real.exp (-μ * d) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hμ) hd)) hC

private theorem nonneg_cost (h : Geometric ν C x l u) : 0 ≤ C := by
  simpa using (norm_nonneg _).trans (h.past 0)

theorem Geometric.left_profile_bound (h : Geometric ν C x l u)
    (hμ : μ ≤ ν) {i : ℤ} (hi : i ≤ 0) :
    ‖x i - l‖ ≤ C * Real.exp (-μ * Profile.distance i) := by
  let n := (-i).toNat
  have he : i = -(n:ℤ) := by unfold n; omega
  rw [he, show Profile.distance (-(n:ℤ)) = (n:ℝ) by simp [Profile.distance]]
  exact (h.past n).trans (decay_le (by positivity) (nonneg_cost h) hμ)

theorem Geometric.right_profile_bound (h : Geometric ν C x l u)
    (hμ : μ ≤ ν) {i : ℤ} (hi : 0 < i) :
    ‖x i - u‖ ≤ C * Real.exp (-μ * Profile.distance i) := by
  let n := (i-1).toNat
  have he : i = (n:ℤ)+1 := by unfold n; omega
  rw [he, show Profile.distance ((n:ℤ)+1) = (n:ℝ) by
    simp [Profile.distance, show ¬(n:ℤ)+1 ≤ 0 by omega]]
  exact (h.future n).trans (decay_le (by positivity) (nonneg_cost h) hμ)

variable {T : S r → Directions.PairOp}

/-- The derivative at a periodic mark is diagonal in the selected product
frame. The derivative at a tail point belongs to the same branch. -/
theorem Fixed.atMark_matrix {j : Fin 3} (hf : b.Fixed j p l) (hx : b.Orbit p x)
    {L : Filter ℤ} (ht : ∀ᶠ i in L, tag i = j)
    (he : ∀ᶠ i in L, ‖x i - l‖ ≤ C * Real.exp (-μ * Profile.distance i))
    (hT : ∀ i, MarkedFrames.Block (T i)) (hm : MarkedFrames.Margin T μ η)
    (hD : ∀ v i, fderiv ℝ (fun z => b.map j (p,z)) l v i = T i (v i)) :
    Profile.AtMark (b.matrix p x)
      (Wiring.block (fun i => MarkedFrames.markFrame (T i))) L μ := by
  refine ⟨fun z => b.map j (p,z), l, x, C, _, _, hf.eq.symm,
    hf.map_smooth.of_le (by simp), hm.1,
    MarkedFrames.diagonal T hT hD, he, ?_⟩
  filter_upwards [ht] with n hn
  rw [← hx.fderiv_map n, hn]

theorem Orbit.left_mark (h : b.Orbit p x) (hl : b.Fixed 0 p l)
    (hg : Geometric ν C x l u) (hμ : μ ≤ ν)
    (hT : ∀ i, MarkedFrames.Block (T i)) (hm : MarkedFrames.Margin T μ η)
    (hD : ∀ v i, fderiv ℝ (fun z => b.map 0 (p,z)) l v i = T i (v i)) :
    Profile.AtMark (b.A p x)
      (Wiring.block (fun i => MarkedFrames.markFrame (T i))) atBot μ := by
  rw [h.A_eq_matrix]
  exact hl.atMark_matrix h ((eventually_lt_atBot (0:ℤ)).mono fun _ hn => tag_left hn)
    ((eventually_le_atBot (0:ℤ)).mono fun _ hn => hg.left_profile_bound hμ hn) hT hm hD

theorem Orbit.right_mark (h : b.Orbit p x) (hu : b.Fixed 2 p u)
    (hg : Geometric ν C x l u) (hμ : μ ≤ ν)
    (hT : ∀ i, MarkedFrames.Block (T i)) (hm : MarkedFrames.Margin T μ η)
    (hD : ∀ v i, fderiv ℝ (fun z => b.map 2 (p,z)) u v i = T i (v i)) :
    Profile.AtMark (b.A p x)
      (Wiring.block (fun i => MarkedFrames.markFrame (T i))) atTop μ := by
  rw [h.A_eq_matrix]
  exact hu.atMark_matrix h ((eventually_gt_atTop (0:ℤ)).mono fun _ hn => tag_right hn)
    ((eventually_gt_atTop (0:ℤ)).mono fun _ hn => hg.right_profile_bound hμ hn) hT hm hD

end Tails

section Blocks

open Trial.ProfileFlight

theorem left_derivative (b : Cut r k) (p : Base ι) (l : Coords r) :
    fderiv ℝ (fun z => b.map 0 (p,z)) l = fderiv ℝ (b.left.flight p) l := rfl

/-- The full right period acts through the target section at both ends. -/
theorem Fixed.right_derivative (hu : b.Fixed 2 p u) (v : Coords r) :
    fderiv ℝ (fun z => b.map 2 (p,z)) u v =
      b.frame (fderiv ℝ (b.right.flight p) (b.frame.symm u) (b.frame.symm v)) := by
  have hm : (p, b.frame.symm u) ∈ b.right.source := hu.mem.1
  have hd := ((b.right.contDiffAt_flight hm).differentiableAt (by simp)).hasFDerivAt
  have hcomp := hd.comp u b.frame.symm.hasFDerivAt
  exact DFunLike.congr_fun (b.frame.hasFDerivAt.comp u hcomp).fderiv v

/-- A permutation of the retained pairs reindexes a block derivative
without inserting a factor from either of the two omitted coordinates. -/
theorem Fixed.right_blocks (hu : b.Fixed 2 p u) (d : S r ≃ S k)
    (hf : b.frame = (coordinates d).symm.toContinuousLinearEquiv)
    {T : S k → Directions.PairOp}
    (hD : ∀ w j, fderiv ℝ (b.right.flight p) (b.frame.symm u) w j = T j (w j))
    (v : Coords r) (i : S r) :
    fderiv ℝ (fun z => b.map 2 (p,z)) u v i = T (d i) (v i) := by
  rw [hu.right_derivative]
  have he (z : Coords k) : b.frame z i = z (d i) := by rw [hf]; rfl
  rw [he, hD, ← he (b.frame.symm v), ContinuousLinearEquiv.apply_symm_apply]

end Blocks

section Nominal

variable {T : S r → Directions.PairOp}

/-- At a nominal connection mere convergence suffices, with a strictly
smaller exponent than the marked spectral gap. -/
theorem Nominal.left_mark (h : b.Nominal p x l u)
    (hμ : 0 < μ) (hm : μ < ν) (hT : ∀ i, MarkedFrames.Block (T i))
    (hg : Profile.Gap ν (fun i => (MarkedFrames.axes (T i)).b)
      (fun i => (MarkedFrames.axes (T i)).b⁻¹))
    (hD : ∀ v i, fderiv ℝ (fun z => b.map 0 (p,z)) l v i = T i (v i)) :
    Profile.AtMark (b.A p x)
      (Wiring.block (fun i => MarkedFrames.markFrame (T i))) atBot μ := by
  refine hg.atMark_left (F := fun z => b.map 0 (p,z)) hμ hm h.first.eq.symm
    (h.first.map_smooth.of_le (by simp)) (MarkedFrames.diagonal T hT hD) h.past ?_ ?_
  · filter_upwards [eventually_lt_atBot (0:ℤ)] with i hi
    rw [h.step i, tag_left hi]
  · filter_upwards [eventually_lt_atBot (0:ℤ)] with i hi
    rw [h.toOrbit.A_eq_matrix, ← h.toOrbit.fderiv_map, tag_left hi]

theorem Nominal.right_mark (h : b.Nominal p x l u)
    (hμ : 0 < μ) (hm : μ < ν) (hT : ∀ i, MarkedFrames.Block (T i))
    (hg : Profile.Gap ν (fun i => (MarkedFrames.axes (T i)).b)
      (fun i => (MarkedFrames.axes (T i)).b⁻¹))
    (hD : ∀ v i, fderiv ℝ (fun z => b.map 2 (p,z)) u v i = T i (v i)) :
    Profile.AtMark (b.A p x)
      (Wiring.block (fun i => MarkedFrames.markFrame (T i))) atTop μ := by
  refine hg.atMark_right (F := fun z => b.map 2 (p,z)) hμ hm h.last.eq.symm
    (h.last.map_smooth.of_le (by simp)) (MarkedFrames.diagonal T hT hD) h.future ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℤ)] with i hi
    rw [h.step i, tag_right hi]
  · filter_upwards [eventually_gt_atTop (0:ℤ)] with i hi
    rw [h.toOrbit.A_eq_matrix, ← h.toOrbit.fderiv_map, tag_right hi]

end Nominal

section Family

variable {J : Type*} {M : J → Type} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
  {r t : ∀ j, M j} {b : ∀ j, Cut (r j) (t j)}
  {p : ∀ j, Base (M j)} {x : ∀ j, ℤ →ᵇ Coords (r j)}
  {l u : ∀ j, Coords (r j)} {ν C B : J → ℝ}
  {L R : ∀ j, S (r j) → Directions.PairOp}

/-- The three inputs to the active linear solve for a family of physical
connections. Slot counts and the choice of the internal slot can be
specified later, independently of the shooting estimates. -/
theorem pullback
    (hc : ∀ j, (b j).Continued (ν j) (C j) (B j) (p j) (x j) (l j) (u j))
    (hμ : ∀ j, μ ≤ ν j)
    (hL : ∀ j i, MarkedFrames.Block (L j i)) (hR : ∀ j i, MarkedFrames.Block (R j i))
    (hmL : ∀ j, MarkedFrames.Margin (L j) μ η) (hmR : ∀ j, MarkedFrames.Margin (R j) μ η)
    (hDL : ∀ j v i, fderiv ℝ (fun z => (b j).map 0 (p j,z)) (l j) v i = L j i (v i))
    (hDR : ∀ j v i, fderiv ℝ (fun z => (b j).map 2 (p j,z)) (u j) v i = R j i (v i)) :
    (∀ j, TrivialKernel ((b j).A (p j) (x j))) ∧
    (∀ j, Profile.AtMark ((b j).A (p j) (x j))
      (Wiring.block (MarkedFrames.frames L j)) atBot μ) ∧
    (∀ j, Profile.AtMark ((b j).A (p j) (x j))
      (Wiring.block (MarkedFrames.frames R j)) atTop μ) :=
  ⟨fun j => (hc j).trivialKernel,
    fun j => (hc j).toOrbit.left_mark (hc j).first (hc j).geometric (hμ j)
      (hL j) (hmL j) (hDL j),
    fun j => (hc j).toOrbit.right_mark (hc j).last (hc j).geometric (hμ j)
      (hR j) (hmR j) (hDR j)⟩

/-- Angular information is not required for the tails of the linearized
equation. The spectral gaps alone suffice for this pullback. -/
theorem pullback_gap
    (hc : ∀ j, (b j).Continued (ν j) (C j) (B j) (p j) (x j) (l j) (u j))
    (hμ : ∀ j, μ ≤ ν j)
    (hL : ∀ j i, MarkedFrames.Block (L j i)) (hR : ∀ j i, MarkedFrames.Block (R j i))
    (hgL : ∀ j, Profile.Gap μ (fun i => (MarkedFrames.axes (L j i)).b)
      (fun i => (MarkedFrames.axes (L j i)).b⁻¹))
    (hgR : ∀ j, Profile.Gap μ (fun i => (MarkedFrames.axes (R j i)).b)
      (fun i => (MarkedFrames.axes (R j i)).b⁻¹))
    (hDL : ∀ j v i, fderiv ℝ (fun z => (b j).map 0 (p j,z)) (l j) v i = L j i (v i))
    (hDR : ∀ j v i, fderiv ℝ (fun z => (b j).map 2 (p j,z)) (u j) v i = R j i (v i)) :
    (∀ j, TrivialKernel ((b j).A (p j) (x j))) ∧
    (∀ j, Profile.AtMark ((b j).A (p j) (x j))
      (Wiring.block (MarkedFrames.frames L j)) atBot μ) ∧
    (∀ j, Profile.AtMark ((b j).A (p j) (x j))
      (Wiring.block (MarkedFrames.frames R j)) atTop μ) :=
  pullback (η := 0) hc hμ hL hR
    (fun j => ⟨hgL j, fun _ _ => abs_nonneg _⟩)
    (fun j => ⟨hgR j, fun _ _ => abs_nonneg _⟩) hDL hDR

/-- The spectral and orbital rates can be decreased to a single positive
rate on a finite signed family before any truncation is fixed. -/
theorem finite_pullback [Finite J]
    (hc : ∀ j, (b j).Continued (ν j) (C j) (B j) (p j) (x j) (l j) (u j))
    (hν : ∀ j, 0 < ν j)
    (hL : ∀ j i, MarkedFrames.Block (L j i)) (hR : ∀ j i, MarkedFrames.Block (R j i))
    (hDL : ∀ j v i, fderiv ℝ (fun z => (b j).map 0 (p j,z)) (l j) v i = L j i (v i))
    (hDR : ∀ j v i, fderiv ℝ (fun z => (b j).map 2 (p j,z)) (u j) v i = R j i (v i)) :
    ∃ μ : ℝ, 0 < μ ∧ (∀ j, μ ≤ ν j) ∧
      (∀ j, MarkedFrames.Margin (L j) μ μ) ∧ (∀ j, MarkedFrames.Margin (R j) μ μ) ∧
      (∀ j, TrivialKernel ((b j).A (p j) (x j))) ∧
      (∀ j, Profile.AtMark ((b j).A (p j) (x j))
        (Wiring.block (MarkedFrames.frames L j)) atBot μ) ∧
      (∀ j, Profile.AtMark ((b j).A (p j) (x j))
        (Wiring.block (MarkedFrames.frames R j)) atTop μ) := by
  have hpos : ∀ᶠ μ : ℝ in 𝓝[>] 0, 0 < μ := self_mem_nhdsWithin
  have hsmall : ∀ᶠ μ : ℝ in 𝓝[>] 0, ∀ j, μ ≤ ν j := by
    refine eventually_all.mpr fun j => ?_
    exact ((gt_mem_nhds (hν j)).filter_mono nhdsWithin_le_nhds).mono fun _ h => le_of_lt h
  obtain ⟨μ, hm, hsmall, hmL, hmR⟩ := (hpos.and (hsmall.and
    ((MarkedFrames.eventual_margin hL).and (MarkedFrames.eventual_margin hR)))).exists
  exact ⟨μ, hm, hsmall, hmL, hmR, pullback hc hsmall hL hR hmL hmR hDL hDR⟩

end Family

end Kirchhoff.Cascade.Cut
