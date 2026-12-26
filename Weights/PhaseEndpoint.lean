module

public import Weights.PhaseTame
public import Kirchhoff.Cascade.MarkedFrames

@[expose] public section

/-!
# Direction estimates in the coordinates at an exchange

These statements use the unstable or stable eigenvector of the
forward period, independent of the stage. For a future band the
chronological transfer is inverted before applying the axis formula.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Cascade.PassiveRoute Cascade.BandLimit
open Cascade.HalfStay (Endpoint)
open Cascade.MarkedFrames (Block along)
open Finset

variable {r : HalfStay.Route} {K M : ℕ} {i : Label}
    {S H : ℕ → ℝ} {e : ℕ → ℕ} {T : Label → ℕ → Op} {B c θ μ : ℝ} {v : Plane}

theorem introduction_inner (hr : Prepared r K) (hK : 2 ≤ K)
    (hv : Endpoint (r.U i (introEdge i)) .past v) (hi : introEdge i ≠ 0) :
    r.model.Inner i .past v := by
  refine HalfStay.Route.inner (i := i) (s := .past) (N := i.1+K+1) hr.returns ?_ hv
  rw [Model.size,past_card]
  obtain ⟨l,d⟩ := i
  cases d <;> simp only [introEdge] at hi ⊢ <;> omega

theorem removal_inner (hr : Prepared r K)
    (hv : Endpoint (r.U i (removeEdge i+1)) .future v) :
    r.model.Inner i .future v := by
  refine HalfStay.Route.inner (i := i) (s := .future) (N := i.1+K+1) hr.returns ?_ hv
  rw [Model.size,future_card,min_self]
  obtain ⟨l,d⟩ := i
  cases d <;> simp only [removeEdge] <;> omega

theorem PreparedBands.past_control (h : PreparedBands r S H e K M T B c θ μ)
    (hr : Prepared r K) (hK : 2 ≤ K) (hi : introEdge i ≤ M)
    (hv : ‖v‖ = 1) (hv' : Endpoint (r.U i (introEdge i)) .past v) :
    let s := pastStart S H e K i
    let t := pastStop S H e i
    let g := magnitude (shift (divisors r S H e T i) s)
    (∀ j, 1 ≤ g j) ∧ ScaledBound (shift (T i) s) g (t-s) B ∧
    Pull (shift (T i) s) g (t-s) v c ∧ ‖axis (travel (T i) s t) v - v‖ ≤ θ := by
  obtain ⟨hb,hp,ha⟩ := (h i).1.1 hi v hv (introduction_inner hr hK hv')
  rw [prepared_end,segment_shift,Nat.add_zero] at ha
  exact ⟨fun _ => divisors_one ..,hb,hp,ha⟩

theorem PreparedBands.future_control (h : PreparedBands r S H e K M T B c θ μ)
    (hr : Prepared r K) (hi : removeEdge i+1 ≤ M)
    (hv : ‖v‖ = 1) (hv' : Endpoint (r.U i (removeEdge i+1)) .future v) :
    let s := futureStart S H e i
    let t := futureStop S H e K M i
    let g := magnitude (mirror (divisors r S H e T i) t)
    (∀ j, 1 ≤ g j) ∧ ScaledBound (reverseOp (T i) t) g (t-s) B ∧
    Pull (reverseOp (T i) t) g (t-s) v c ∧ ‖axis (adjugate (travel (T i) s t)) v - v‖ ≤ θ := by
  obtain ⟨hb,hp,ha⟩ := (h i).1.2 hi v hv (fun _ => removal_inner hr hv')
  have hst := future_order S H e K hi
  rw [prepared_end,segment_reverse _ (by omega),Nat.zero_add,Nat.sub_sub_self hst] at ha
  exact ⟨fun _ => divisors_one ..,hb,hp,ha⟩

theorem PreparedBands.introduction (h : PreparedBands r S H e K M T B c θ μ)
    (hr : Prepared r K) (hK : 2 ≤ K) (hi : introEdge i ≤ M)
    {U : PairOp} (hu : Block U) (hm : r.U i (introEdge i) = ofPairOp U) :
    let s := pastStart S H e K i
    let t := pastStop S H e i
    ‖axis (travel (T i) s t) (along U .past) - along U .past‖ ≤ θ := by
  obtain ⟨hv,_,hv'⟩ := hu.endpoint .past
  rw [← hm] at hv'
  exact (h.past_control hr hK hi hv hv').2.2.2

theorem PreparedBands.removal (h : PreparedBands r S H e K M T B c θ μ)
    (hr : Prepared r K) (hi : removeEdge i+1 ≤ M)
    {U : PairOp} (hu : Block U) (hm : r.U i (removeEdge i+1) = ofPairOp U) :
    let s := futureStart S H e i
    let t := futureStop S H e K M i
    ‖axis (adjugate (travel (T i) s t)) (along U .future) - along U .future‖ ≤ θ := by
  obtain ⟨hv,_,hv'⟩ := hu.endpoint .future
  rw [← hm] at hv'
  exact (h.future_control hr hi hv hv').2.2.2

end Kirchhoff.Weights.Phase
