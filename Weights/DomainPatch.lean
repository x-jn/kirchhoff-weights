module

public import Weights.ChartRadialDefs
public import Weights.DomainProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Nested supports for the normal-coordinate kernels

The center and the integration variable have independent compact cutoffs.
For small radii the cutoffs are identically one on the active part of the
kernel. Both cutoffs stay in the given normal chart.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open Set Filter Function Metric
open scoped ContDiff Topology ENat

variable {d : ℕ} {G : Space d → Space d →L[ℝ] Space d}
  {V : Set (Space d)} {a : Space d}

structure Patch (R : Radial G V a) where
  ε : ℝ
  c : ℝ
  C : ℝ
  pos : 0 < ε
  low : 0 < c
  high : 0 < C
  inside : closedBall a ε ×ˢ closedBall a ε ⊆ R.D
  bounds : ∀ x ∈ closedBall a ε, ∀ y ∈ closedBall a ε,
    c * ‖y-x‖ ^ 2 ≤ R.q (x,y) ∧ R.q (x,y) ≤ C * ‖y-x‖ ^ 2

namespace Patch

variable {R : Radial G V a} (P : Patch R)

def U := ball a (P.ε / 8)

def K := closedBall a P.ε

def radius := Real.sqrt P.c * (P.ε / 8)

theorem radius_pos : 0 < P.radius :=
  mul_pos (Real.sqrt_pos.mpr P.low) (div_pos P.pos (by norm_num))

theorem radius_sq : P.radius ^ 2 = P.c * (P.ε / 8) ^ 2 := by
  rw [radius, mul_pow, Real.sq_sqrt P.low.le]

theorem mem_U : a ∈ P.U := mem_ball_self (div_pos P.pos (by norm_num))

theorem open_U : IsOpen P.U := isOpen_ball

theorem U_subset : P.U ⊆ P.K :=
  ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [P.pos]))

theorem K_subset : P.K ⊆ V := by
  intro x hx
  exact (R.sub_D (P.inside (show (x,x) ∈ P.K ×ˢ P.K from ⟨hx,hx⟩))).1

theorem compact_K : IsCompact P.K := isCompact_closedBall _ _

def cut : ContDiffBump a := ⟨P.ε / 2, P.ε, half_pos P.pos, half_lt_self P.pos⟩

theorem cut_support : tsupport (⇑P.cut) = P.K := P.cut.tsupport_eq

theorem cut_zero {x : Space d} (hx : x ∉ P.K) : P.cut x = 0 :=
  image_eq_zero_of_notMem_tsupport (mt (show x ∈ tsupport (⇑P.cut) → x ∈ P.K by
    rw [P.cut_support]; exact id) hx)

theorem cut_one {x : Space d} (hx : x ∈ P.U) : P.cut x = 1 :=
  P.cut.one_of_mem_closedBall (closedBall_subset_closedBall
    (show P.ε / 8 ≤ P.ε / 2 by linarith [P.pos]) (ball_subset_closedBall hx))

theorem gap {x y : Space d} (hx : x ∈ P.U) (hy : y ∈ P.K)
    (hfar : y ∉ ball a P.cut.rIn) : P.radius ^ 2 < R.q (x,y) := by
  have h : P.ε / 8 < ‖y-x‖ := by
    have h₀ : dist x a < P.ε / 8 := mem_ball.mp hx
    have h₁ : P.ε / 2 ≤ dist y a := le_of_not_gt hfar
    rw [← dist_eq_norm]
    linarith [dist_triangle y x a, P.pos]
  rw [P.radius_sq]
  exact (mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith [P.pos]) h) P.low).trans_le
    (P.bounds _ (P.U_subset hx) _ hy).1

def lift (F : ℝ × Space d × Space d → ℝ) (p : ℝ × Space d × Space d) : ℝ :=
  P.cut p.2.1 * P.cut p.2.2 * F p

theorem lift_zero (F : ℝ × Space d × Space d → ℝ)
    (r : ℝ) (x : Space d) {y : Space d} (hy : y ∉ P.K) : P.lift F (r,x,y) = 0 := by
  simp [lift, P.cut_zero hy]

theorem lift_smooth {I : Set ℝ} (ho : IsOpen I) {k : ℕ∞}
    {F : ℝ × Space d × Space d → ℝ}
    (hs : ContDiffOn ℝ k F (I ×ˢ R.D)) :
    ContDiffOn ℝ k (P.lift F) (I ×ˢ univ) := by
  intro p hp
  by_cases h : p.2 ∈ P.K ×ˢ P.K
  · have hF := hs.contDiffAt ((ho.prod R.open_D).mem_nhds
      (show p ∈ I ×ˢ R.D from ⟨hp.1,P.inside h⟩))
    have hcut : ContDiff ℝ k (fun q : ℝ × Space d × Space d => P.cut q.2.1 * P.cut q.2.2) :=
      (P.cut.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
        (P.cut.contDiff.comp (contDiff_snd.comp contDiff_snd))
    exact (hcut.contDiffAt.mul hF).contDiffWithinAt
  have hz : P.lift F =ᶠ[𝓝 p] (0 : ℝ × Space d × Space d → ℝ) := by
    have hc := P.compact_K.isClosed.prod P.compact_K.isClosed
    filter_upwards [continuousAt_snd.eventually (hc.isOpen_compl.mem_nhds h)] with q hq
    change q.2 ∉ P.K ×ˢ P.K at hq
    by_cases hq₁ : q.2.1 ∈ P.K
    · exact P.lift_zero F q.1 q.2.1 (fun h₂ => hq ⟨hq₁,h₂⟩)
    · simp [lift, P.cut_zero hq₁]
  exact (contDiffAt_const.congr_of_eventuallyEq hz).contDiffWithinAt

end Patch

end Kirchhoff.Weights.Domains.Chart
