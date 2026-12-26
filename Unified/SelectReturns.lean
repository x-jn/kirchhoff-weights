module

public import Unified.SelectOld
public import Unified.SelectKnown
public import Unified.SelectSigned

@[expose] public section

/-!
# From physical one-step bounds on an arbitrary prior solution

The reference at signed index k uses the current parameter of the
old solution and the frequency in the units of its own edge. A
pointwise error at the damping scale suffices, since the edge length
times that scale is uniformly small on a fixed family of waits.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors
open Weights.CutReference Weights.Coupled Weights.Phase Modal.Mark Finset Filter
open Damping.Waits (err)
open Forecast (Parameter)
open scoped Topology

variable {a f g β E R ρ τ θ μ δ ν α D Z B F W J Y L : ℝ}
    {V : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B₀ V y T} {X : Four m P} {p K M n s j : ℕ} [NeZero p]
    {z : Param p} {b : Levels} {q : Stage.Passive.Constants}
    {𝒱 S H : ℕ → ℝ} {e : ℕ → ℕ} {w : Label → ℝ} {γ : ℝ → ℝ} {i : Label}
    {U : Label → ℕ → Op} {u : ℕ → Parameter}

structure OldSteps (X : Four m P) (w : Label → ℝ) (R : ℝ) (𝒱 S H : ℕ → ℝ)
    (e : ℕ → ℕ) (K M : ℕ) (U : Label → ℕ → Op) (L ν : ℝ) : Prop where
  det : ∀ i j, (U i j).det = 1
  edges : ∀ h < M,
    let s := middle S H e h
    let n := Weights.Phase.outgoing S H e h
    let N := n + 1 + minimum S H (h+1)
    ∃ u : ℕ → Parameter, (∀ j ≤ N, ‖u j - (β,E)‖ ≤ ν/2) ∧
      (∀ j < N, ‖u (j+1) - u j‖ ≤ L * err 𝒱 R a (h/4)) ∧
      ∀ i, h ∈ bands K i → ∀ j < N,
        ‖U i (s+j) - ofPairOp ((connectionPeriod X w R h (u j) ((j:ℤ)-n)).U
          (w i / Damping.Waits.freq R a (h/4)))‖ ≤ L * err 𝒱 R a (h/4)

def RoomForSteps (a R D L δ ν : ℝ) (K : ℕ) (𝒱 H : ℕ → ℝ) : Prop :=
  D/R ≤ ν/2 ∧ L * (5 + (width K:ℝ)) * Stage.total a R 𝒱 H ≤ min ν (δ/4)

theorem room_for_steps {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}
    (hf : Stage.Family a 𝒰 𝒮 ℋ) (hδ : 0 < δ) (hν : 0 < ν) (D L : ℝ) (K : ℕ) :
    ∀ᶠ R : ℝ in atTop, RoomForSteps a R D L δ ν K (𝒰 R) (ℋ R) := by
  have h₁ := hf.total_tendsto.const_mul (L * (5 + (width K:ℝ)))
  rw [mul_zero] at h₁
  have h₂ : Tendsto (fun R : ℝ => D/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact (h₂.eventually (ge_mem_nhds (half_pos hν))).and
    (h₁.eventually (ge_mem_nhds (lt_min hν (by positivity : 0 < δ/4))))

theorem RoomForSteps.sum (h : RoomForSteps a R D L δ ν K 𝒱 H)
    (hw : Stage.Schedule a R 𝒱 S H) (he : ∀ j, e j ≤ width K) (hL : 0 ≤ L) (m : ℕ) :
    ((Weights.Phase.outgoing S H e m + 1 + minimum S H (m+1) : ℕ) : ℝ) *
      (L * err 𝒱 R a (m/4)) ≤ min ν (δ/4) := by
  refine le_trans ?_ h.2
  refine (mul_le_mul_of_nonneg_right (hw.edge_bound (common_allowed S H he) m).2
    (mul_nonneg hL (hw.errpos (m/4)).le)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw.term_le (m/4)) (by positivity))
  exact le_of_eq (by ring)

theorem Known.return_cost_eq
    (h : Known X K z b θ μ δ ν α D Z R 𝒱 S H B F W J Y q ρ τ γ)
    (hw : ∀ i, |w i - R * Ω a f g (factors z) i| ≤ D)
    (hu : ‖u j - (β,E)‖ ≤ ν/2) :
    returnCost X w R M s n u U i j =
      ‖U i (s+j) - ofPairOp ((connectionPeriod X w R M (u j) ((j:ℤ)-n)).U
        (w i / Damping.Waits.freq R a (M/4)))‖ := by
  have ho := h.setup.native hw (hu.trans (half_le_self h.setup.ready.predict.le)) M
  simp only [returnCost,fill,suffix,Nat.add_sub_cancel_left]
  exact congrArg (fun A => ‖U i (s+j) - A‖) (matrixStep_period ho _ _)

theorem Known.old_regular
    (h : Known X K z b θ μ δ ν α D Z R 𝒱 S H B F W J Y q ρ τ γ)
    (hw : ∀ i, |w i - R * Ω a f g (factors z) i| ≤ D)
    (he : ∀ j, e j ≤ width K) (hL : 0 ≤ L)
    (hsmall : RoomForSteps a R D L δ ν K 𝒱 H)
    (hold : OldSteps X w R 𝒱 S H e K M U L ν) :
    RegularPath (itinerary P (factors z)) S H e K M U b.C b.q (δ/2) := by
  refine h.setup.ready.from_returns hw hsmall.1 ⟨hold.det,?_⟩
  intro m hm s n N
  have hn := hsmall.sum h.setup.ready.ready.clock he hL m
  obtain ⟨u,hu,hv,ht⟩ := hold.edges m hm
  refine ⟨u,hu,(Forecast.variation_le hv).trans (hn.trans (min_le_left ..)),?_⟩
  intro i hi
  have hx : ∀ j ∈ range N, returnCost X w R m s n u U i j ≤ L * err 𝒱 R a (m/4) := by
    intro j hj
    have hj' := mem_range.mp hj
    rw [h.return_cost_eq hw (hu j hj'.le)]
    exact ht i hi j hj'
  refine (sum_le_sum hx).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact hn.trans (min_le_right ..)

end Kirchhoff.Unified.Select
