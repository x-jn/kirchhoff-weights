module

public import Weights.CutJointBox
public import Weights.SlowWitness

@[expose] public section

/-!
# The physical passive tests on the full reference neighborhood

The continued marks are evaluated in the native clock of their
incident cut. The extra oscillator on the first switch has no
nonzero solution tending to zero in both time directions.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference

open Filter Metric Modal Modal.Mark Hyperbolic Cascade Cascade.MarkTemplates Cascade.Factors CutAssembly
open scoped Topology

def Separated (A : CutOpen.Op) (μ : ℝ) : Prop :=
  Area A ∧ Saddle A ∧ ∀ v : Plane, v ≠ 0 → ∀ t : ℝ, A v = t • v →
    |t| < Real.exp (-2*μ) ∨ Real.exp (2*μ) < |t|

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}
    {P : System a f g β E y T} {X : Four m P} {δ D : ℝ}

def matrix (m : MovingMarks β E B V y T) (P : System a f g β E y T)
    (r : Fin 4) (d : Bool) (s : Parameters) (ρ : ℝ) : CutOpen.Op :=
  let p := input a f g r s
  let h := nominalRates a f g r
  passiveTransfer p.1.1 p.2 (m.pointAt a r (pair r) (P r).v d h p) ρ
    (m.timeAt a r (pair r) d h p)

theorem matrix_value (P : System a f g β E y T) {r : Fin 4} {d : Bool}
    {s : Parameters} {ρ : ℝ} :
    |tr (matrix m P r d s ρ)| = value m a f g r d s ρ :=
  (m.score_native (P r) (nominalRates a f g r) d (input a f g r s,ρ)).symm

theorem matrix_separated (P : System a f g β E y T) {r : Fin 4} {d : Bool}
    {s : Parameters} {ρ : ℝ} (ht : margin δ < value m a f g r d s ρ) :
    Separated (matrix m P r d s ρ) δ := by
  have hA : Area (matrix m P r d s ρ) := passiveTransfer_area _ _ _ _ _
  rw [← matrix_value P] at ht
  exact ⟨hA,hA.saddle_of_trace ((margin_lower _).trans_lt ht),
    fun _ hv _ he => eigen_gap hA ht hv he⟩

namespace JointRoom

variable (H : JointRoom X δ D) {q : ℝ × ℝ} {z : Profile.Quad}
    (hq : q ∈ closedBall (β,E) δ) (hz : z ∈ closedBall (1 : Profile.Quad) δ)

include H hq hz

theorem external :
    Separated (matrix m P 0 false (q,z) (a*f*z 2)) δ ∧
    Separated (matrix m P 0 true (q,z) (f*z 0)) δ ∧
    Separated (matrix m P 2 false (q,z) (a*g*z 3)) δ ∧
    Separated (matrix m P 2 true (q,z) (g*z 1)) δ := by
  have h := H.tests q hq z hz
  exact ⟨matrix_separated P h.newF,matrix_separated P h.oldF,
    matrix_separated P h.newG,matrix_separated P h.oldG⟩

theorem nextG (d : Bool) : Separated (matrix m P 0 d (q,z) (a*g*z 3)) δ := by
  have h := H.tests q hq z hz
  cases d
  · exact matrix_separated P h.left
  · exact matrix_separated P h.right

theorem previousF {v : Plane} (hv : v ≠ 0) (t : ℝ) :
    matrix m P 2 false (q,z) (f*z 0) v ≠ t • v := by
  have hA : Area (matrix m P 2 false (q,z) (f*z 0)) := passiveTransfer_area _ _ _ _ _
  refine NominalTests.no_real_multiplier hA ?_ hv t
  rw [matrix_value P]
  exact (H.tests q hq z hz).elliptic

theorem no_solution {x v : ℝ → ℝ}
    (hs : let p := input a f g 0 (q,z)
      BoundStates.Solves (Factors.profile q.1 p.2 (start (p,(X 0).x p 0))) (a*g*z 3) x v)
    (hl : Tendsto (fun t => (x t,v t)) atBot (𝓝 0))
    (hr : Tendsto (fun t => (x t,v t)) atTop (𝓝 0)) :
    ∀ t, x t = 0 ∧ v t = 0 :=
  NoPassiveDecay.solves (H.free q hq z hz) hs hl hr

end JointRoom

end Kirchhoff.Weights.CutReference
