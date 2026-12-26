module

public import Kirchhoff.Cascade.SignedBranch
public import Kirchhoff.Cascade.CutDecay

@[expose] public section

/-!
# Signed cut connections in a common frame

On the left tail signs act directly on the source coordinates. On the
right they act on the target coordinates before transport by the fixed
frame. This retains the original slot permutation, including on a switch
that replaces the high mode. The resulting time-dependent isometries
preserve the inverse bound exactly.
-/

noncomputable section

namespace Kirchhoff.Cascade.Cut

open Modal Modal.Mark Set Filter Function BoundedContinuousFunction
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι} {e : ι → ℝ}
  (b : Cut r k) (he : ∀ i, e i ^ 2 = 1) (hr : e r = 1) (hk : e k = 1)

def signed : Cut r k where
  left := b.left.signed he hr hr
  fly := b.fly.signed he hr hk
  right := b.right.signed he hk hk
  frame := b.frame

/-- The sign on the right is computed in the target axes. -/
def coordSign (e : ι → ℝ) : Bool → Coords r →L[ℝ] Coords r
  | false => signedCoords r e
  | true => b.frame.toContinuousLinearMap ∘L signedCoords k e ∘L
      b.frame.symm.toContinuousLinearMap

def pointSign (e : ι → ℝ) (d : Bool) : Params r →L[ℝ] Params r :=
  (ContinuousLinearMap.fst ℝ (Base ι) (Coords r)).prod
    (b.coordSign e d ∘L ContinuousLinearMap.snd ℝ (Base ι) (Coords r))

theorem coordSign_right (x : Coords r) :
    b.coordSign e true x = b.frame (signedCoords k e (b.frame.symm x)) := rfl

include he in
theorem coordSign_twice (d : Bool) (x : Coords r) :
    b.coordSign e d (b.coordSign e d x) = x := by
  cases d
  · exact signedCoords_twice he x
  · rw [coordSign_right, coordSign_right, b.frame.symm_apply_apply,
      signedCoords_twice he, b.frame.apply_symm_apply]

include he in
theorem pointSign_twice (d : Bool) (q : Params r) :
    b.pointSign e d (b.pointSign e d q) = q :=
  Prod.ext rfl (b.coordSign_twice he d q.2)

theorem target_pointSign (q : Params r) :
    b.target (b.pointSign e true q) = signedParams k e (b.target q) :=
  Prod.ext rfl (b.frame.symm_apply_apply _)

include he in
theorem norm_coordSign (hf : ∀ z, ‖b.frame z‖ = ‖z‖) (d : Bool) (z : Coords r) :
    ‖b.coordSign e d z‖ = ‖z‖ := by
  cases d
  · exact norm_signedCoords he z
  · rw [coordSign_right, hf, norm_signedCoords he, ← hf (b.frame.symm z),
      b.frame.apply_symm_apply]

/-- Side of the input and output coordinates for the three local maps. -/
def before (j : Fin 3) : Bool := decide (j = 2)
def after (j : Fin 3) : Bool := decide (j ≠ 0)
def atNode (n : ℤ) : Bool := decide (0 < n)

theorem before_tag (n : ℤ) : before (tag n) = atNode n := by
  unfold tag
  split_ifs <;> simp [before, atNode] <;> omega

theorem after_tag (n : ℤ) : after (tag n) = atNode (n+1) := by
  unfold tag
  split_ifs <;> simp [after, atNode] <;> omega

theorem signed_time (j : Fin 3) (q : Params r) :
    (b.signed he hr hk).time j (b.pointSign e (before j) q) = b.time j q := by
  fin_cases j
  · exact b.left.signed_time he hr hr q
  · exact b.fly.signed_time he hr hk q
  · change (b.right.signed he hk hk).time (b.target (b.pointSign e true q)) =
      b.right.time (b.target q)
    rw [b.target_pointSign, Branch.signed_time]

theorem signed_source (j : Fin 3) (q : Params r) :
    b.pointSign e (before j) q ∈ (b.signed he hr hk).source j ↔ q ∈ b.source j := by
  have hm : b.pointSign e (before j) q ∈ (b.signed he hr hk).domain j ↔ q ∈ b.domain j := by
    fin_cases j
    · exact b.left.signed_mem he hr hr
    · exact b.fly.signed_mem he hr hk
    · change b.target (b.pointSign e true q) ∈ (b.right.signed he hk hk).source ↔
        b.target q ∈ b.right.source
      rw [b.target_pointSign, Branch.signed_mem]
  exact and_congr hm (by rw [b.signed_time])

theorem signed_map {j : Fin 3} {q : Params r} (hq : q ∈ b.source j) :
    (b.signed he hr hk).map j (b.pointSign e (before j) q) =
      b.coordSign e (after j) (b.map j q) := by
  fin_cases j
  · exact b.left.signed_map he hr hr hq.1
  · change b.frame ((b.fly.signed he hr hk).map (signedParams r e q)) =
      b.coordSign e true (b.frame (b.fly.map q))
    rw [b.coordSign_right, b.frame.symm_apply_apply, b.fly.signed_map he hr hk hq.1]
  · change b.frame ((b.right.signed he hk hk).map (b.target (b.pointSign e true q))) =
      b.coordSign e true (b.frame (b.right.map (b.target q)))
    rw [b.target_pointSign, b.coordSign_right, b.frame.symm_apply_apply,
      b.right.signed_map he hk hk hq.1]

theorem fderiv_signed_map {j : Fin 3} {q : Params r} (hq : q ∈ b.source j)
    (v : Params r) :
    fderiv ℝ ((b.signed he hr hk).map j) (b.pointSign e (before j) q)
      (b.pointSign e (before j) v) = b.coordSign e (after j) (fderiv ℝ (b.map j) q v) := by
  have hm := (b.signed_source he hr hk j q).mpr hq
  have h₁ := (((b.signed he hr hk).smooth_map hm).differentiableAt
    (by simp)).hasFDerivAt.comp q (b.pointSign e (before j)).hasFDerivAt
  have h₂ := (b.coordSign e (after j)).hasFDerivAt.comp q
    ((b.smooth_map hq).differentiableAt (by simp)).hasFDerivAt
  have h₃ : ((b.signed he hr hk).map j ∘ b.pointSign e (before j)) =ᶠ[𝓝 q]
      b.coordSign e (after j) ∘ b.map j := by
    filter_upwards [(b.open_source j).mem_nhds hq] with x hx using b.signed_map he hr hk hx
  exact DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq h₃)) v

variable (hf : ∀ z, ‖b.frame z‖ = ‖z‖)

/-- Sign change at each actual time index of the two-sided connection. -/
def signedPath (x : ℤ →ᵇ Coords r) : ℤ →ᵇ Coords r :=
  ofNormedAddCommGroupDiscrete (fun n => b.coordSign e (atNode n) (x n)) ‖x‖
    (fun n => (b.norm_coordSign he hf _ _).le.trans (x.norm_coe_le_norm n))

theorem signedPath_apply (x : ℤ →ᵇ Coords r) (n : ℤ) :
    b.signedPath he hf x n = b.coordSign e (atNode n) (x n) := rfl

theorem signedPath_isometry : Isometry (b.signedPath he hf) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have h (n : ℤ) :
      ‖(b.signedPath he hf x - b.signedPath he hf y) n‖ = ‖(x-y) n‖ := by
    simp only [sub_apply, signedPath_apply, ← map_sub, b.norm_coordSign he hf]
  exact le_antisymm (norm_le_of_nonempty.mpr fun n => (h n).le.trans ((x-y).norm_coe_le_norm n))
    (norm_le_of_nonempty.mpr fun n => (h n).ge.trans
      ((b.signedPath he hf x - b.signedPath he hf y).norm_coe_le_norm n))

/-- Isometric changes of axes can depend on the time index. The forcing
transforms at the arrival index and the same constant works at every weight. -/
theorem isometric_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A D : ℤ → E →L[ℝ] E} {w : ℤ → ℝ} {K : ℝ} (Q : ℤ → E →L[ℝ] E)
    (hQ : ∀ n x, Q n (Q n x) = x) (hn : ∀ n x, ‖Q n x‖ = ‖x‖)
    (hc : ∀ n x, D n (Q n x) = Q (n+1) (A n x))
    (h : Bilateral.HasInverse A w K) : Bilateral.HasInverse D w K where
  nonneg := h.nonneg
  solve y M hy := by
    obtain ⟨x, hx, hM, hu⟩ := h.solve (fun n => Q n (y n)) M
      (fun n => by simpa only [hn] using hy n)
    refine ⟨fun n => Q n (x n), fun n => ?_, fun n => ?_, ?_⟩
    · dsimp only
      rw [hx, map_add, hQ, hc]
    · rw [hn]
      exact hM n
    · rintro z hz ⟨R,hR⟩
      have hz' : (fun n => Q n (z n)) = x := by
        apply hu
        · intro n
          have hcn := hc n (Q n (z n))
          rw [hQ] at hcn
          rw [hz, map_add, hcn, hQ]
        · exact ⟨R, fun n => by simpa only [hn] using hR n⟩
      funext n
      rw [← hz', hQ]

theorem pointSign_orbit (p : Base ι) (x : ℤ →ᵇ Coords r) (n : ℤ) :
    b.pointSign e (before (tag n)) (p,x n) = (p,b.signedPath he hf x n) := by
  rw [before_tag]
  rfl

theorem signed_time_left (p : Base ι) (l : Coords r) :
    (b.signed he hr hk).time 0 (p,b.coordSign e false l) = b.time 0 (p,l) :=
  b.signed_time he hr hk 0 (p,l)

theorem signed_time_right (p : Base ι) (u : Coords r) :
    (b.signed he hr hk).time 2 (p,b.coordSign e true u) = b.time 2 (p,u) :=
  b.signed_time he hr hk 2 (p,u)

variable {b} {p : Base ι} {x : ℤ →ᵇ Coords r} {l u : Coords r} {μ C K : ℝ}

theorem Orbit.signed (h : b.Orbit p x) (he : ∀ i, e i ^ 2 = 1) (hr : e r = 1)
    (hk : e k = 1) (hf : ∀ z, ‖b.frame z‖ = ‖z‖) :
    (b.signed he hr hk).Orbit p (b.signedPath he hf x) where
  mem n := by
    rw [← b.pointSign_orbit]
    exact (b.signed_source he hr hk _ _).2 (h.mem n)
  step n := by
    rw [← b.pointSign_orbit, b.signed_map he hr hk (h.mem n), b.signedPath_apply,
      after_tag, h.step n]

theorem Orbit.signed_matrix (h : b.Orbit p x) (he : ∀ i, e i ^ 2 = 1) (hr : e r = 1)
    (hk : e k = 1) (hf : ∀ z, ‖b.frame z‖ = ‖z‖) (n : ℤ) (v : Coords r) :
    (b.signed he hr hk).matrix p (b.signedPath he hf x) n (b.coordSign e (atNode n) v) =
      b.coordSign e (atNode (n+1)) (b.matrix p x n v) := by
  have H := b.fderiv_signed_map he hr hk (h.mem n) (0,v)
  rw [before_tag, after_tag] at H
  exact H

theorem Orbit.signed_inverse (h : b.Orbit p x) (he : ∀ i, e i ^ 2 = 1) (hr : e r = 1)
    (hk : e k = 1) (hf : ∀ z, ‖b.frame z‖ = ‖z‖) {w : ℤ → ℝ}
    (hi : Bilateral.HasInverse (b.matrix p x) w K) :
    Bilateral.HasInverse ((b.signed he hr hk).matrix p (b.signedPath he hf x)) w K :=
  isometric_inverse (fun n => b.coordSign e (atNode n)) (fun n => b.coordSign_twice he (atNode n))
    (fun n => b.norm_coordSign he hf (atNode n)) (h.signed_matrix he hr hk hf) hi

theorem Fixed.signed_left (h : b.Fixed 0 p l) (he : ∀ i, e i ^ 2 = 1) (hr : e r = 1)
    (hk : e k = 1) :
    (b.signed he hr hk).Fixed 0 p (b.coordSign e false l) where
  mem := (b.signed_source he hr hk 0 (p,l)).mpr h.mem
  eq := (congrArg (b.coordSign e false) h.eq).trans (b.signed_map he hr hk h.mem).symm

theorem Fixed.signed_right (h : b.Fixed 2 p u) (he : ∀ i, e i ^ 2 = 1) (hr : e r = 1)
    (hk : e k = 1) :
    (b.signed he hr hk).Fixed 2 p (b.coordSign e true u) where
  mem := (b.signed_source he hr hk 2 (p,u)).mpr h.mem
  eq := (congrArg (b.coordSign e true) h.eq).trans (b.signed_map he hr hk h.mem).symm

theorem Geometric.signed (h : Geometric μ C x l u) (he : ∀ i, e i ^ 2 = 1)
    (hf : ∀ z, ‖b.frame z‖ = ‖z‖) :
    Geometric μ C (b.signedPath he hf x) (b.coordSign e false l) (b.coordSign e true u) where
  past n := by
    rw [b.signedPath_apply, show atNode (-(n:ℤ)) = false by simp [atNode],
      ← map_sub, b.norm_coordSign he hf]
    exact h.past n
  future n := by
    rw [b.signedPath_apply, show atNode ((n:ℤ)+1) = true by simp [atNode],
      ← map_sub, b.norm_coordSign he hf]
    exact h.future n

/-- Each tail is reflected in its own section coordinates. The open
domains retain the closures of all visits after reflection. -/
theorem Continued.signed (h : b.Continued μ C K p x l u) (he : ∀ i, e i ^ 2 = 1)
    (hr : e r = 1) (hk : e k = 1) (hf : ∀ z, ‖b.frame z‖ = ‖z‖) :
    (b.signed he hr hk).Continued μ C K p (b.signedPath he hf x)
      (b.coordSign e false l) (b.coordSign e true u) where
  toOrbit := h.toOrbit.signed he hr hk hf
  first := h.first.signed_left he hr hk
  last := h.last.signed_right he hr hk
  geometric := h.geometric.signed he hf
  inverse := h.toOrbit.signed_inverse he hr hk hf h.inverse
  inside j := by
    have ht : closure ((fun n => (p,b.signedPath he hf x n)) '' {n | tag n = j}) ⊆
        b.pointSign e (before j) ⁻¹' closure ((fun n => (p,x n)) '' {n | tag n = j}) := by
      refine closure_minimal ?_ (isClosed_closure.preimage (b.pointSign e (before j)).continuous)
      rintro _ ⟨n, hn, rfl⟩
      change tag n = j at hn
      apply subset_closure
      refine ⟨n, hn, ?_⟩
      dsimp only
      rw [← hn, ← b.pointSign_orbit, b.pointSign_twice he]
    intro q hq
    have hq' := (b.signed_source he hr hk j (b.pointSign e (before j) q)).mpr
      (h.inside j (ht hq))
    rwa [b.pointSign_twice he] at hq'

end Kirchhoff.Cascade.Cut
