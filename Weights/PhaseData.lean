module

public import Weights.PhaseEndpoint
public import Weights.PhaseCalendar
public import Unified.StageZetaFuture

@[expose] public section

/-!
# The prepared transfer data in the physical estimates

The interior, its chronological cuts and its expanding divisors come
from the phase construction. Only the exterior transport and the arc
duration bounds remain to be supplied by the growth estimates.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Cascade.PassiveRoute
open Cascade.HalfStay (Endpoint)
open Damping.Waits (nodeGen nodeGen_mono nodeGen_middle)
open Unified.Stage.Passive Finset

variable {r : HalfStay.Route} {K M : ℕ} {i : Label}
    {S H D : ℕ → ℝ} {e : ℕ → ℕ} {T : Label → ℕ → Op}
    {A B c θ μ α d : ℝ} {v : Plane}

def pastDivisors (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ)
    (K : ℕ) (T : Label → ℕ → Op) (i : Label) :=
  magnitude (shift (divisors r S H e T i) (pastStart S H e K i))

def futureDivisors (r : HalfStay.Route) (S H : ℕ → ℝ) (e : ℕ → ℕ)
    (K M : ℕ) (T : Label → ℕ → Op) (i : Label) :=
  magnitude (mirror (divisors r S H e T i) (futureStop S H e K M i))

theorem past_generation (S H : ℕ → ℝ) (e : ℕ → ℕ) (K : ℕ) (i : Label) :
    ∀ j ∈ Ico (pastStart S H e K i) (pastStop S H e i),
      i.1 ≤ nodeGen S H (outgoing S H e) j + K + 1 := by
  intro j hj
  have hs : Damping.Waits.middle S H (outgoing S H e) (4*(i.1-K)) ≤ j :=
    (mem_Ico.mp hj).1
  have hg := nodeGen_mono S H (outgoing S H e) hs
  rw [nodeGen_middle] at hg
  omega

theorem PreparedBands.past_data (h : PreparedBands r S H e K M T B c θ μ)
    (hr : Prepared r K) (hK : 2 ≤ K) (hi : 1 ≤ i.1) (hm : introEdge i ≤ M)
    (hrate : PreparationRate r μ) (hμ : 0 ≤ μ)
    (hv : ‖v‖ = 1) (hv' : Endpoint (r.U i (introEdge i)) .past v)
    (hd : ∀ j, (T i j).det = 1)
    (hdur : ∀ j < pastStop S H e i, D j ≤ d)
    (hfar : ProductBound (T i) 0 (pastStart S H e K i)
      (A * Real.exp (α/64 * H (i.1-1)))) :
    let s := pastStart S H e K i
    let t := pastStop S H e i
    let G := pastDivisors r S H e K T i
    PastData (T i) D G v s t A B c d μ α (H (i.1-1)) ∧
    (i ≠ (1,Letter.F) → Real.exp (2*μ*H (i.1-1)) ≤ divisor G 0 (t-s)) := by
  obtain ⟨hg,hb,hp,_⟩ := h.past_control hr hK hm hv hv'
  have htrack := (h i).2.1 hm
  exact ⟨⟨hd,hdur,hg,hb,hp,hfar,htrack.earlier hrate hμ (fun _ => divisors_one ..) hK hi⟩,
    htrack.past hrate hμ (fun _ => divisors_one ..) hK hi⟩

theorem PreparedBands.future_data (h : PreparedBands r S H e K M T B c θ μ)
    (hr : Prepared r K) (hm : removeEdge i+1 ≤ M)
    (hv : ‖v‖ = 1) (hv' : Endpoint (r.U i (removeEdge i+1)) .future v)
    (hd : ∀ j, (T i j).det = 1)
    (hdur : ∀ j ∈ Ico (futureStart S H e i) (middle S H e M), 0 ≤ D j)
    (hfar : ProductBound (T i) (futureStop S H e K M i) (middle S H e M)
      (Real.exp (α/16 * S i.1))) :
    FutureData (T i) D (futureDivisors r S H e K M T i) v
      (futureStart S H e i) (futureStop S H e K M i) (middle S H e M) B c α (S i.1) := by
  obtain ⟨hg,hb,hp,_⟩ := h.future_control hr hm hv hv'
  exact ⟨hd,hdur,hg,hb,hp,hfar⟩

theorem past_exterior (hA : 1 ≤ A) (hα : 0 ≤ α) (hH : 0 ≤ H (i.1-1))
    (hold : K < i.1 → ProductBound (T i) 0 (middle S H e (4*(i.1-K)))
      (A * Real.exp (α/64 * H (i.1-1)))) :
    ProductBound (T i) 0 (pastStart S H e K i) (A * Real.exp (α/64 * H (i.1-1))) := by
  by_cases hi : K < i.1
  · exact hold hi
  rw [pastStart,Nat.sub_eq_zero_of_le (le_of_not_gt hi),Nat.mul_zero,middle_zero]
  exact (ProductBound.empty _ _).mono
    (one_le_mul_of_one_le_of_one_le hA (Real.one_le_exp_iff.mpr (by positivity)))

theorem future_exterior (hα : 0 ≤ α) (hS : 0 ≤ S i.1)
    (hold : 4*(i.1+K+1) < M → ProductBound (T i) (middle S H e (4*(i.1+K+1)))
      (middle S H e M) (Real.exp (α/16 * S i.1))) :
    ProductBound (T i) (futureStop S H e K M i) (middle S H e M) (Real.exp (α/16 * S i.1)) := by
  rw [futureStop,endMark]
  rcases lt_or_ge (4*(i.1+K+1)) M with hi|hi
  · rw [min_eq_left hi.le]
    exact hold hi
  rw [min_eq_right hi]
  exact (ProductBound.empty _ _).mono (Real.one_le_exp_iff.mpr (by positivity))

end Kirchhoff.Weights.Phase
