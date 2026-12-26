module

public import Weights.CutMovingFamily
public import Weights.InverseTail

@[expose] public section

/-!
# Reference orbits on a full parameter ball

The center can be any of the selected factor values. One closed ball
controls every return, including the central flight. Both the derivatives
and finite increments of the tail differences decay exponentially. The
fixed-energy slice is identified with the actual selected family.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference

open Filter Set Metric Modal Modal.Mark Cascade Cascade.MarkTemplates CutAssembly
open scoped ContDiff Topology BoundedContinuousFunction

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {r : Fin 4}

/-- Data on one compact parameter ball. The canonical two-mode charts
supply both marks and periods of each incident cut. -/
structure Reference (m : MovingMarks β E B V y T)
    (P : Family a f g β E y T r) (h : Rates r) where
  x : MovingMarks.Base r → ℤ →ᵇ Chart r
  d : ℝ
  μ : ℝ
  C : ℝ
  K : ℝ
  radius : 0 < d
  rate : 0 < μ
  small : μ < 1
  bound : 0 < C
  inverse_bound : 0 < K
  anchors : ∀ d, anchor a r (pair r) d h ∈ V
  initial : x ((β,E),h) = P.x h
  slice : ∀ᶠ H in 𝓝 h, x ((β,E),H) = P.x H
  control : Inverse.TailControl x (m.left P h) (m.right P h) ((β,E),h) d μ C
  continued : ∀ p ∈ closedBall ((β,E),h) d,
    P.b.Continued μ C K p (x p) (m.left P h p) (m.right P h p)
  identified : ∀ p ∈ closedBall ((β,E),h) d, m.Identified P h p
  smooth : ∀ p ∈ closedBall ((β,E),h) d,
    ContDiffAt ℝ 2 x p ∧ ContDiffAt ℝ 2 (m.left P h) p ∧ ContDiffAt ℝ 2 (m.right P h) p

variable (m : MovingMarks β E B V y T) (P : Family a f g β E y T r) {h : Rates r}

/-- Existence is proved for the very same bilateral orbit, at every
admissible anchor, using the inverse already constructed for that orbit. -/
theorem exists_reference (hw : h ∈ P.W) (hk : ∀ d, anchor a r (pair r) d h ∈ V) :
    Nonempty (Reference m P h) := by
  obtain ⟨x,ν,A,K,hν,hA,hK,hx,hx',hs,hc⟩ := m.continued P hw hk
  obtain ⟨hl,hu⟩ := m.smooth_fixed P hk
  have hx₂ : ContDiffAt ℝ 2 x ((β,E),h) := hx'.of_le (by simp)
  have hl₂ : ContDiffAt ℝ 2 (m.left P h) ((β,E),h) := hl.of_le (by simp)
  have hu₂ : ContDiffAt ℝ 2 (m.right P h) ((β,E),h) := hu.of_le (by simp)
  obtain ⟨d,M,hd,hM,ht⟩ := Inverse.exponential_tail hx₂ hl₂ hu₂ hν hA
    (hc.mono fun _ hq => hq.1.geometric)
  obtain ⟨b,hb,hb'⟩ := nhds_basis_closedBall.eventually_iff.mp
    (hc.and ((hx₂.eventually (by decide)).and
      ((hl₂.eventually (by decide)).and (hu₂.eventually (by decide)))))
  let μ := min (ν/2) (1/2)
  have hp : 0 < μ := lt_min (by positivity) (by norm_num)
  have hs' : μ < 1 := (min_le_right _ _).trans_lt (by norm_num : (1:ℝ)/2 < 1)
  have H := ht.mono (min_le_left d b) (min_le_left (ν/2) (1/2)) hM.le le_rfl
  refine ⟨⟨x,min d b,μ,M,K,lt_min hd hb,hp,hs',hM,hK,hk,hx,hs,H,?_,?_,?_⟩⟩
  · intro q hq
    have hg := (hb' (closedBall_subset_closedBall (min_le_right _ _) hq)).1.1
    exact ⟨hg.toOrbit,hg.first,hg.last,H.size q hq,hg.inverse,hg.inside⟩
  · exact fun q hq => (hb' (closedBall_subset_closedBall (min_le_right _ _) hq)).1.2
  · exact fun q hq => (hb' (closedBall_subset_closedBall (min_le_right _ _) hq)).2

namespace Reference

variable {m P} (X : Reference m P h)

theorem marks_lipschitz :
    ∀ p ∈ closedBall ((β,E),h) X.d, ∀ q ∈ closedBall ((β,E),h) X.d,
      ‖m.left P h p - m.left P h q‖ ≤ 2 * X.C * ‖p-q‖ ∧
      ‖m.right P h p - m.right P h q‖ ≤ 2 * X.C * ‖p-q‖ := by
  intro p hp q hq
  have hs (i : ℤ) : ‖Inverse.markAt (m.left P h) (m.right P h) i p -
      Inverse.markAt (m.left P h) (m.right P h) i q‖ ≤ 2 * X.C * ‖p-q‖ := by
    have hx : ‖X.x p i - X.x q i‖ ≤ X.C * ‖p-q‖ :=
      ((X.x p - X.x q).norm_coe_le_norm i).trans (X.control.ordinary p hp q hq)
    have he : Real.exp (-X.μ * UniformInverse.Profile.distance i) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr X.rate.le)
        (UniformInverse.Profile.distance_nonneg _))
    have ht := (X.control.change i p hp q hq).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right X.bound.le he) (norm_nonneg _))
    unfold Inverse.tailAt at ht
    rw [sub_sub_sub_comm] at ht
    have hb := norm_sub_le (X.x p i - X.x q i)
      (X.x p i - X.x q i - (Inverse.markAt (m.left P h) (m.right P h) i p -
        Inverse.markAt (m.left P h) (m.right P h) i q))
    rw [sub_sub_cancel] at hb
    linarith
  exact ⟨hs 0,hs 1⟩

end Reference

end Kirchhoff.Weights.CutReference
