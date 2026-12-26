module

public import Weights.PhaseData
public import Unified.StagePassiveReady

@[expose] public section

/-!
# Physical amplitude and stability of the selected passive motions

The inner vector is the prescribed eigenvector of the nominal
forward return. Both inequalities use the same transfer path as
the phase tests. Only a nonempty exterior requires a transport
estimate.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Cascade.PassiveRoute
open Cascade.HalfStay (Endpoint)
open Unified.Stage Unified.Stage.Passive Finset

variable {r : HalfStay.Route} {q : Unified.Stage.Passive.Constants}
    {K W M : ℕ} {i : Label} {V S H D D' Δ : ℕ → ℝ} {e : ℕ → ℕ}
    {T U : Label → ℕ → Op} {a R α μ β γ θ : ℝ} {v : Plane}

def pastMotion (a R β γ : ℝ) (S H : ℕ → ℝ) (e : ℕ → ℕ) (K : ℕ)
    (T : Label → ℕ → Op) (D : ℕ → ℝ) (i : Label) (v : Plane) :=
  let s := pastStart S H e K i
  let t := pastStop S H e i
  zeta (T i) (exponent a R β γ S H (outgoing S H e) D) t (travel (T i) s t) v

def futureMotion (a R β γ : ℝ) (S H : ℕ → ℝ) (e : ℕ → ℕ) (K M : ℕ)
    (T : Label → ℕ → Op) (D : ℕ → ℝ) (i : Label) (v : Plane) :=
  let s := futureStart S H e i
  let t := futureStop S H e K M i
  zeta (T i) (exponent a R β γ S H (outgoing S H e) D) s
    (adjugate (travel (T i) s t)) v

theorem PreparedBands.past_zeta (h : PreparedBands r S H e K M T q.B q.c θ μ)
    (hr : Prepared r K) (hK : 2 ≤ K) (hi : 1 ≤ i.1) (hm : introEdge i ≤ M)
    (hrate : PreparationRate r μ) (u : Uniform q a R α μ V S H K W)
    (hS : ∀ l, S (l+1) ≤ 2*S l)
    (p : LabelClock a R α β γ V S H (outgoing S H e) K W i.1 q.d)
    (hv : ‖v‖ = 1) (hv' : Endpoint (r.U i (introEdge i)) .past v)
    (hd : ∀ j, (T i j).det = 1)
    (hdur : ∀ j < pastStop S H e i, D j ≤ q.d)
    (hfar : K < i.1 → ProductBound (T i) 0 (middle S H e (4*(i.1-K)))
      (q.A * Real.exp (α/64 * H (i.1-1)))) :
    let z := pastMotion a R β γ S H e K T D i v
    (∀ j ≤ pastStop S H e i, ‖z j‖ ≤ pastCap q.A q.B q.c) ∧
    (i ≠ (1,Letter.F) → ∀ j ≤ pastStart S H e K i, ‖z j‖ ≤ Real.exp (-μ*H (i.1-1))) := by
  have hx := past_exterior (i := i) (T := T) (S := S) (H := H) (e := e) (K := K)
    q.hA u.damping.alpha.le (u.damping.Hnonneg _) hfar
  obtain ⟨ht,he⟩ := h.past_data hr hK hi hm hrate u.positive.le hv hv' hd hdur hx
  have ho := past_order S H e (by omega : 1 ≤ K) i
  exact ⟨fun _ hj => ht.bound p (u.displacement _) u.positive u.decay (u.previous hS _)
    (past_generation S H e K i) ho hj,fun hne _ hj =>
      ht.initial p (u.displacement _) u.positive u.decay (u.previous hS _) u.past (he hne) ho hj⟩

theorem PreparedBands.future_zeta (h : PreparedBands r S H e K M T q.B q.c θ μ)
    (hr : Prepared r K) (hm : removeEdge i+1 ≤ M) (u : Uniform q a R α μ V S H K W)
    (p : LabelClock a R α β γ V S H (outgoing S H e) K W i.1 q.d)
    (hv : ‖v‖ = 1) (hv' : Endpoint (r.U i (removeEdge i+1)) .future v)
    (hd : ∀ j, (T i j).det = 1)
    (hdur : ∀ j ∈ Ico (futureStart S H e i) (middle S H e M), 0 ≤ D j)
    (hfar : 4*(i.1+K+1) < M → ProductBound (T i) (middle S H e (4*(i.1+K+1)))
      (middle S H e M) (Real.exp (α/16 * S i.1))) :
    ∀ j ∈ Icc (futureStart S H e i) (middle S H e M),
      ‖futureMotion a R β γ S H e K M T D i v j‖ ≤ (√(cutoff α S i.1))⁻¹ := by
  have hx := future_exterior (i := i) (T := T) (S := S) (H := H) (e := e) (K := K)
    u.damping.alpha.le (zero_le_one.trans (u.damping.Sle _)) hfar
  have ht := h.future_data hr hm hv hv' hd hdur hx
  intro j hj
  exact ht.bound p (u.displacement _) u.future (future_order S H e K hm)
    (mem_Icc.mp hj).1 (mem_Icc.mp hj).2

theorem PreparedBands.past_difference (h : PreparedBands r S H e K M T q.B q.c θ μ)
    (h' : PreparedBands r S H e K M U q.B q.c θ μ)
    (hr : Prepared r K) (hK : 2 ≤ K) (hi : 1 ≤ i.1) (hm : introEdge i ≤ M)
    (hrate : PreparationRate r μ) (u : Uniform q a R α μ V S H K W)
    (hS : ∀ l, S (l+1) ≤ 2*S l)
    (p : LabelClock a R α β γ V S H (outgoing S H e) K W i.1 q.d)
    (hv : ‖v‖ = 1) (hv' : Endpoint (r.U i (introEdge i)) .past v)
    (hd : ∀ j, (T i j).det = 1) (hd' : ∀ j, (U i j).det = 1)
    (hdur : ∀ j < pastStop S H e i, D j ≤ q.d)
    (hdur' : ∀ j < pastStop S H e i, D' j ≤ q.d)
    (hx : ProductBound (T i) 0 (pastStart S H e K i)
      (q.A * Real.exp (α/64 * H (i.1-1))))
    (hx' : ProductBound (U i) 0 (pastStart S H e K i)
      (q.A * Real.exp (α/64 * H (i.1-1))))
    (hΔ : ∀ j, 0 ≤ Δ j)
    (hD : ∀ j < pastStop S H e i, |D j - D' j| ≤ q.C * Δ j)
    (hnear : ∀ j, pastStart S H e K i ≤ j → j < pastStop S H e i →
      ‖T i j - U i j‖ ≤ q.C * Δ j)
    (hfar : ∀ j < pastStart S H e K i, ‖T i j - U i j‖ ≤ q.C * Damping.Waits.freq R a i.1 * Δ j) :
    ∀ j ≤ pastStop S H e i, ‖pastMotion a R β γ S H e K T D i v j -
      pastMotion a R β γ S H e K U D' i v j‖ ≤
        Damping.Waits.freq R a i.1 ^ 2 * ∑ k ∈ range (pastStop S H e i), Δ k := by
  obtain ⟨ht,_⟩ := h.past_data hr hK hi hm hrate u.positive.le hv hv' hd hdur hx
  obtain ⟨hu,_⟩ := h'.past_data hr hK hi hm hrate u.positive.le hv hv' hd' hdur' hx'
  intro j hj
  exact ht.stability hu p (u.displacement _) u.positive u.decay (u.previous hS _) hv
    (past_generation S H e K i) (past_order S H e (by omega) i) hΔ hD hnear hfar hj

theorem PreparedBands.future_difference (h : PreparedBands r S H e K M T q.B q.c θ μ)
    (h' : PreparedBands r S H e K M U q.B q.c θ μ)
    (hr : Prepared r K) (hm : removeEdge i+1 ≤ M) (u : Uniform q a R α μ V S H K W)
    (p : LabelClock a R α β γ V S H (outgoing S H e) K W i.1 q.d)
    (hv : ‖v‖ = 1) (hv' : Endpoint (r.U i (removeEdge i+1)) .future v)
    (hd : ∀ j, (T i j).det = 1) (hd' : ∀ j, (U i j).det = 1)
    (hdur : ∀ j ∈ Ico (futureStart S H e i) (middle S H e M), 0 ≤ D j)
    (hdur' : ∀ j ∈ Ico (futureStart S H e i) (middle S H e M), 0 ≤ D' j)
    (hx : ProductBound (T i) (futureStop S H e K M i) (middle S H e M)
      (Real.exp (α/16 * S i.1)))
    (hx' : ProductBound (U i) (futureStop S H e K M i) (middle S H e M)
      (Real.exp (α/16 * S i.1)))
    (hΔ : ∀ j, 0 ≤ Δ j)
    (hD : ∀ j ∈ Ico (futureStart S H e i) (middle S H e M), |D j - D' j| ≤ q.C * Δ j)
    (hnear : ∀ j, futureStart S H e i ≤ j → j < futureStop S H e K M i →
      ‖T i j - U i j‖ ≤ q.C * Δ j)
    (hfar : ∀ j, futureStop S H e K M i ≤ j → j < middle S H e M →
      ‖T i j - U i j‖ ≤ q.C * Damping.Waits.freq R a i.1 * (radius a R V S H (outgoing S H e) j * Δ j)) :
    ∀ j ∈ Icc (futureStart S H e i) (middle S H e M),
      ‖futureMotion a R β γ S H e K M T D i v j -
        futureMotion a R β γ S H e K M U D' i v j‖ ≤
      Damping.Waits.freq R a i.1 ^ 2 * (cutoff α S i.1)⁻¹ *
        ((∑ k ∈ Ico (futureStart S H e i) (futureStop S H e K M i), Δ k) +
          ∑ k ∈ Ico (futureStart S H e i) j, radius a R V S H (outgoing S H e) k * Δ k) := by
  have ht := h.future_data hr hm hv hv' hd hdur hx
  have hu := h'.future_data hr hm hv hv' hd' hdur' hx'
  intro j hj
  exact ht.stability hu p (u.displacement _) u.future hv hΔ hD hnear hfar
    (future_order S H e K hm) (mem_Icc.mp hj).1 (mem_Icc.mp hj).2

end Kirchhoff.Weights.Phase
