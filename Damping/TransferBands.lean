module

public import Damping.TransferProducts
public import Weights.PhaseData

@[expose] public section

/-!
# Exterior transport and prepared bands

The factor at a chronological node is the true reduced transfer. The
interior estimates come from the prepared directions. The exterior,
determinant, and duration assumptions follow from the same trial.
-/

noncomputable section
namespace Damping.Transfer.Modal.Trial

open Kirchhoff.Cascade Kirchhoff.Cascade.Directions Kirchhoff.Cascade.PassiveRoute
open Kirchhoff.Cascade.HalfStay (Endpoint)
open Kirchhoff.Weights.Phase
open Kirchhoff.Weights.Old (Reference)
open Kirchhoff.Unified.Stage (Schedule)
open Kirchhoff.Unified.Stage.Passive

variable {ι : Type*} [DecidableEq ι] {Q : Set (ℝ × ℝ)}
variable {F : Trace ι} {X : Guide ι Q} {P : Reference Q}
variable {a R b L C T m J M ε κ B Y r α θ c ω : ℝ}
variable {U S H : ℕ → ℝ} {e : ℕ → ℕ} {N W K : ℕ}
variable {i : Kirchhoff.Cascade.Label} {A : Kirchhoff.Cascade.Label → ℕ → Op}
    {v : Plane} {G d t μ : ℝ} {z : HalfStay.Route}

variable (h : Trial F X a R b L C T m J M ε κ U S H (outgoing S H e) (middle S H e N))
    (hc : Constants C T m J Y M) (hw : Schedule a R U S H)
    (he : ∀ m, e m ≤ W) (hb : Budget a R α B C T m J Y M r κ U S H W)
    (hk : Width a c B M r θ α K) (hi : Modal.Label a R F.base B c ω F.friction U i.1)
    (hα : 0 < α)
    (heq : A i = F.plane a R ω S H (outgoing S H e) (middle S H e N))
    (hband : PreparedBands z S H e K N A G d t μ) (hz : Prepared z K)

include h hc hw he hb hk hi hα heq hband hz


theorem past_data (hl : 1 ≤ i.1) (hm : introEdge i ≤ N)
    (hrate : PreparationRate z μ) (hμ : 0 ≤ μ)
    (hv : ‖v‖ = 1) (hv' : Endpoint (z.U i (introEdge i)) .past v) :
    let s := pastStart S H e K i
    let q := pastStop S H e i
    let g := pastDivisors z S H e K A i
    PastData (A i) F.duration g v s q (pastConst (2*M) a c) G d T μ α (H (i.1-1)) ∧
    (i ≠ (1,Letter.F) → Real.exp (2*μ*H (i.1-1)) ≤ divisor g 0 (q-s)) := by
  have hq : pastStop S H e i ≤ middle S H e N := (middle_strict S H e).monotone hm
  refine hband.past_data hz hk.large hl hm hrate hμ hv hv' ?_ ?_ ?_
  · rw [heq]
    exact h.det hc hw hb hi
  · exact fun j hj => (h.valid.times j (hj.trans_le hq)).2
  · rw [heq]
    exact h.past_products hc hw (common_allowed _ _ he) hb hk hi hα le_rfl
      ((past_order _ _ _ (by have := hk.large; omega) i).trans hq)

theorem future_data (hθ : θ < 1) (hS : ∀ j, S (j+1) ≤ a^θ * S j)
    (hr : 0 ≤ r) (hr' : r < 1)
    (hd : Long F X P S H (outgoing S H e) Y r (middle S H e N)) (hP : P.Regular Y)
    (hm : removeEdge i+1 ≤ N)
    (hv : ‖v‖ = 1) (hv' : Endpoint (z.U i (removeEdge i+1)) .future v) :
    FutureData (A i) F.duration (futureDivisors z S H e K N A i) v
      (futureStart S H e i) (futureStop S H e K N i) (middle S H e N) G d α (S i.1) := by
  refine hband.future_data hz hm hv hv' ?_ ?_ ?_
  · rw [heq]
    exact h.det hc hw hb hi
  · exact fun j hj => (h.valid.times j (Finset.mem_Ico.mp hj).2).1
  · rw [heq]
    apply h.future_products hc hw (common_allowed _ _ he) hb hk hi hθ hS hα hr hr' hd hP
    unfold futureStop endMark
    rcases le_total N (4*(i.1+K+1)) with h₁|h₂
    · exact .inl (by rw [min_eq_right h₁])
    · exact .inr (by rw [min_eq_left h₂]; exact le_rfl)

end Damping.Transfer.Modal.Trial
