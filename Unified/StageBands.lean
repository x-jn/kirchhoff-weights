module

public import Damping.TransferBands
public import Unified.StagePassiveReady

@[expose] public section

/-!
# The physical band estimates on a family of trial arcs

Both sides of every switch use the reduced products of the same
physical trace. The long divisor is retained on the past side except
at the first label of type F.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Passive

open Cascade Cascade.Directions Cascade.Products Cascade.PassiveRoute
open Cascade.HalfStay (Endpoint)
open Weights.Phase
open Damping.Transfer
open Damping.Transfer.Modal (Trace)
open Weights.Old (Reference)
open Real

structure PreparedTrial (q : Constants) (a R α μ : ℝ)
    (V S H : ℕ → ℝ) (e : ℕ → ℕ) (K W N : ℕ)
    (F : Trace Label) (A : Label → ℕ → Op) (z : HalfStay.Route) where
  Q : Set (ℝ × ℝ)
  X : Modal.Guide Label Q
  P : Reference Q
  b : ℝ
  L : ℝ
  C : ℝ
  T : ℝ
  m : ℝ
  J : ℝ
  M : ℝ
  ε : ℝ
  κ : ℝ
  B : ℝ
  Y : ℝ
  r : ℝ
  θ : ℝ
  c : ℝ
  t : ℝ
  uniform : Uniform q a R α μ V S H K W
  extra : ∀ i, e i ≤ W
  trial : Modal.Trial F X a R b L C T m J M ε κ V S H (Weights.Phase.outgoing S H e) (middle S H e N)
  constants : Damping.Transfer.Constants C T m J Y M
  budget : Damping.Transfer.Budget a R α B C T m J Y M r κ V S H W
  width : Damping.Transfer.Width a c B M r θ α K
  bounds : ∀ i, introEdge i < N → Modal.Label a R F.base B c (F.frequency i) F.friction V i.1
  reduced : ∀ i, introEdge i < N →
    A i = F.plane a R (F.frequency i) S H (Weights.Phase.outgoing S H e) (middle S H e N)
  bands : PreparedBands z S H e K N A q.B q.c t μ
  prepared : Prepared z K
  rate : PreparationRate z μ
  decay : θ < 1
  growth : ∀ j, S (j+1) ≤ a^θ * S j
  nonneg : 0 ≤ r
  ratio : r < 1
  covers : Modal.Long F X P S H (Weights.Phase.outgoing S H e) Y r (middle S H e N)
  regular : P.Regular Y
  large : pastConst (2*M) a c ≤ q.A
  duration : T ≤ q.d

namespace PreparedTrial

variable {q : Constants} {a R α μ : ℝ} {V S H : ℕ → ℝ} {e : ℕ → ℕ} {K W N : ℕ}
    {F : Trace Label} {A : Label → ℕ → Op} {z : HalfStay.Route} {i : Label}
    {v : Plane} (u : PreparedTrial q a R α μ V S H e K W N F A z)
include u

theorem clock (hi : introEdge i < N) :
    LabelClock a R α F.base (F.friction (F.frequency i)) V S H (Weights.Phase.outgoing S H e) K W i.1 q.d :=
  u.uniform.clock (common_allowed S H u.extra) (u.bounds i hi).beta
    (u.bounds i hi).sign (u.bounds i hi).ceiling

theorem past (hi : introEdge i < N) (hl : 1 ≤ i.1)
    (hv : ‖v‖ = 1) (hp : Endpoint (z.U i (introEdge i)) .past v) :
    let s := pastStart S H e K i
    let t := pastStop S H e i
    let g := pastDivisors z S H e K A i
    PastData (A i) F.duration g v s t q.A q.B q.c q.d μ α (H (i.1-1)) ∧
    (i ≠ (1,Letter.F) → exp (2*μ*H (i.1-1)) ≤ divisor g 0 (t-s)) := by
  obtain ⟨d,hg⟩ := u.trial.past_data u.constants u.uniform.damping.toReady.toSchedule
    u.extra u.budget u.width (u.bounds i hi) u.uniform.damping.alpha (u.reduced i hi)
    u.bands u.prepared hl hi.le u.rate u.uniform.positive.le hv hp
  exact ⟨⟨d.det,fun j hj => (d.dur j hj).trans u.duration,d.growth,d.band,d.pull,
    d.far.mono (mul_le_mul_of_nonneg_right u.large (exp_pos _).le),d.expansion⟩,hg⟩

theorem future (hi : introEdge i < N) (hl : removeEdge i+1 ≤ N)
    (hv : ‖v‖ = 1) (hp : Endpoint (z.U i (removeEdge i+1)) .future v) :
    FutureData (A i) F.duration (futureDivisors z S H e K N A i) v
      (futureStart S H e i) (futureStop S H e K N i) (middle S H e N) q.B q.c α (S i.1) :=
  u.trial.future_data u.constants u.uniform.damping.toReady.toSchedule u.extra u.budget
    u.width (u.bounds i hi) u.uniform.damping.alpha (u.reduced i hi) u.bands u.prepared
    u.decay u.growth u.nonneg u.ratio u.covers u.regular hl hv hp

end PreparedTrial
end Kirchhoff.Unified.Stage.Passive
