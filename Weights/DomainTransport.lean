module

public import Weights.DomainDiagonal
public import Weights.ChartTransport
import Mathlib.Tactic.Ring

/-!
# Transport amplitudes for radial averages

The Euler equation in the fibre of the exponential chart becomes a
transport equation for the second argument of the squared distance.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart.Radial

open Set Filter Function
open scoped Topology ContDiff RealInnerProductSpace

variable {d : ℕ} {V : Set (Space d)} {a : Space d}
  {G : Space d → Space d →L[ℝ] Space d} {b : Space d → Space d}
  (R : Radial G V a) {A : Space d × Space d → ℝ}

def drift (b : Space d → Space d) (z : Space d × Space d) : ℝ :=
  -(applyY G b R.q z / 2) - d

def source (b : Space d → Space d) (j : ℕ) (A : Space d × Space d → ℝ)
    (z : Space d × Space d) : ℝ :=
  flowY G R.q A z + (R.drift b z + 2*(j : ℝ)) * A z

def normal (f : Space d × Space d → ℝ) (z : Space d × Space d) : ℝ := f (z.1,R.exp z)

def pull (f : Space d × Space d → ℝ) (z : Space d × Space d) : ℝ := f (z.1,R.log z)

theorem smooth_normal (ha : ContDiffOn ℝ ∞ A R.D) : ContDiffOn ℝ ∞ (R.normal A) R.T :=
  ha.comp (s := R.T) (f := fun z : Space d × Space d => (z.1,R.exp z))
    (contDiffOn_fst.prodMk R.smooth_exp) (fun z hz => R.map_exp z hz)

theorem smooth_pull (ha : ContDiffOn ℝ ∞ A R.T) : ContDiffOn ℝ ∞ (R.pull A) R.D :=
  ha.comp (s := R.D) (f := fun z : Space d × Space d => (z.1,R.log z))
    (contDiffOn_fst.prodMk R.smooth_log) (fun z hz => R.map_log z hz)

theorem normal_log (A : Space d × Space d → ℝ) {z : Space d × Space d} (hz : z ∈ R.D) :
    R.normal A (z.1,R.log z) = A z := by simp [normal, R.exp_log _ hz]

theorem pull_deriv (ha : ContDiffOn ℝ ∞ A R.T)
    {z : Space d × Space d} (hz : z ∈ R.D) :
    flowY G R.q (R.pull A) z = 2 * fderiv ℝ A (z.1,R.log z) (0,R.log z) := by
  have hd := ((R.smooth_log.contDiffAt (R.open_D.mem_nhds hz)).differentiableAt (by simp))
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk hd.hasFDerivAt
  have hA := ((ha.contDiffAt (R.open_T.mem_nhds (R.map_log _ hz))).differentiableAt (by simp))
  have he := (hA.hasFDerivAt.comp z h).fderiv
  unfold flowY
  refine Eq.trans (congrArg (fun L : Space d × Space d →L[ℝ] ℝ =>
    L (0,G z.2 (R.grad z))) he) ?_
  change fderiv ℝ A (z.1,R.log z) (0,fderiv ℝ R.log z (0,G z.2 (R.grad z))) = _
  rw [R.radial _ hz, show ((0 : Space d), (2 : ℝ) • R.log z) =
    (2 : ℝ) • ((0 : Space d), R.log z) by simp, map_smul, smul_eq_mul]

theorem drift_smooth (hg : ContDiffOn ℝ ∞ G V) (hb : ContDiffOn ℝ ∞ b V) :
    ContDiffOn ℝ ∞ (R.normal (R.drift b)) R.T :=
  R.smooth_normal (((smooth_applyY R.open_D R.sub_D hg hb R.smooth_q).div_const
    2).neg.sub contDiffOn_const)

theorem drift_zero (b : Space d → Space d)
    (hs : ∀ x ∈ V, ∀ u v, ⟪G x u,v⟫ = ⟪u,G x v⟫) (x : Space d) (hx : (x,0) ∈ R.T) :
    R.normal (R.drift b) (x,0) = 0 := by
  have hD := R.map_exp _ hx
  change (x,R.exp (x,0)) ∈ R.D at hD
  rw [R.exp_zero x hx] at hD
  change -(applyY G b R.q (x,R.exp (x,0)) / 2) - d = 0
  rw [R.exp_zero x hx, R.applyY_diag b hD (hs _ (R.sub_D hD).1)]
  ring

theorem amplitude_zero (hg : ContDiffOn ℝ ∞ G V) (hb : ContDiffOn ℝ ∞ b V)
    (hs : ∀ x ∈ V, ∀ u v, ⟪G x u,v⟫ = ⟪u,G x v⟫) :
    ∃ A : Space d × Space d → ℝ, ContDiffOn ℝ ∞ A R.D ∧
      (∀ z ∈ R.D, 0 < A z) ∧ (∀ x, (x,x) ∈ R.D → A (x,x) = 1) ∧
      ∀ z ∈ R.D, R.source b 0 A z = 0 := by
  obtain ⟨A, hA, hp, h0, h⟩ := exists_transport_zero R.open_T R.star
    (R.drift_smooth hg hb) (R.drift_zero b hs)
  refine ⟨R.pull A, R.smooth_pull hA, fun z hz => hp _ (R.map_log _ hz), ?_, ?_⟩
  · intro x hx
    have he := R.map_log _ hx
    change (x,R.log (x,x)) ∈ R.T at he
    rw [R.log_diag _ hx] at he
    simp [pull, R.log_diag _ hx, h0 x he]
  · intro z hz
    have he := h _ (R.map_log _ hz)
    rw [R.normal_log _ hz] at he
    rw [source, R.pull_deriv hA hz]
    simpa only [Nat.cast_zero, mul_zero, add_zero, pull] using he

theorem amplitude_succ (hg : ContDiffOn ℝ ∞ G V) (hb : ContDiffOn ℝ ∞ b V)
    (hs : ∀ x ∈ V, ∀ u v, ⟪G x u,v⟫ = ⟪u,G x v⟫)
    {j : ℕ} (hj : 0 < j) {F : Space d × Space d → ℝ} (hF : ContDiffOn ℝ ∞ F R.D) :
    ∃ A : Space d × Space d → ℝ, ContDiffOn ℝ ∞ A R.D ∧
      ∀ z ∈ R.D, R.source b j A z = F z := by
  obtain ⟨A, hA, h⟩ := exists_transport_succ R.open_T R.star
    (R.drift_smooth hg hb) (R.drift_zero b hs) hj (R.smooth_normal hF)
  refine ⟨R.pull A, R.smooth_pull hA, fun z hz => ?_⟩
  have he := h _ (R.map_log _ hz)
  rw [R.normal_log _ hz, R.normal_log _ hz] at he
  rw [source, R.pull_deriv hA hz]
  exact he

end Kirchhoff.Weights.Domains.Chart.Radial
