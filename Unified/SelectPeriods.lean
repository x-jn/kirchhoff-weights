module

public import Unified.SelectReturns
public import Weights.PhaseShotsClose

@[expose] public section

/-!
# A pointwise period comparison suffices on the old solution

The old periods have the physical damping shear. The connection
periods in the predictor are undamped. The comparison uses the
frequency bounds for every label, including labels outside the
support of the current solution.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors
open Weights.CutReference Weights.Coupled Weights.Phase Modal.Mark Filter
open Damping.Waits (err)
open Forecast (Parameter)
open Weights.Old (Period)
open scoped Topology

variable {a f g β E R ρ τ θ μ δ ν α D Z B F W J Y L C : ℝ}
    {V : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B₀ V y T} {X : Four m P} {p K M : ℕ} [NeZero p]
    {z : Param p} {b : Levels} {q : Stage.Passive.Constants}
    {𝒱 S H : ℕ → ℝ} {e : ℕ → ℕ} {w : Label → ℝ} {γ : ℝ → ℝ}
    {U : Label → ℕ → Op}

structure OldPeriods (X : Four m P) (w : Label → ℝ) (γ : ℝ → ℝ)
    (R : ℝ) (𝒱 S H : ℕ → ℝ) (e : ℕ → ℕ) (K M : ℕ) (U : Label → ℕ → Op)
    (L C ν : ℝ) : Prop where
  det : ∀ i j, (U i j).det = 1
  edges : ∀ h < M,
    let s := middle S H e h
    let n := Weights.Phase.outgoing S H e h
    let N := n + 1 + minimum S H (h+1)
    let ε := err 𝒱 R a (h/4)
    ∃ u : ℕ → Parameter, ∃ Q : ℕ → Period, (∀ j ≤ N, ‖u j - (β,E)‖ ≤ ν/2) ∧
      (∀ j < N, ‖u (j+1) - u j‖ ≤ C * ε) ∧
      ∀ j < N,
        let A := connectionPeriod X w R h (u j) ((j:ℤ)-n)
        Period.Valid L A ∧ Period.Valid L (Q j) ∧ Period.Close A (Q j) (C*ε) ∧
        ∀ i, h ∈ bands K i → U i (s+j) =
          ofPairOp (Damping.Transfer.reduced (√β * γ (w i) / w i) (Q j)
            (w i / Damping.Waits.freq R a (h/4)))

def RoomForPeriods (a R D L C G δ ν : ℝ) (K : ℕ) (𝒱 H : ℕ → ℝ) : Prop :=
  RoomForSteps a R D (stepCost a L G C C K) δ ν K 𝒱 H ∧
    (G * Stage.total a R 𝒱 H)^2 ≤ (2*1)⁻¹

theorem room_for_periods {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}
    (hf : Stage.Family a 𝒰 𝒮 ℋ) (hδ : 0 < δ) (hν : 0 < ν) (D L C G : ℝ) (K : ℕ) :
    ∀ᶠ R : ℝ in atTop, RoomForPeriods a R D L C G δ ν K (𝒰 R) (ℋ R) := by
  have ht := (hf.total_tendsto.const_mul G).pow 2
  simp only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at ht
  exact (room_for_steps hf hδ hν D (stepCost a L G C C K) K).and
    (ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < (2*1)⁻¹)))

theorem Known.old_steps
    (h : Known X K z b θ μ δ ν α D Z R 𝒱 S H B F W J Y q ρ τ γ)
    (hw : ∀ i, |w i - R * Ω a f g (factors z) i| ≤ D)
    (hL : 1 ≤ L) (hs : RoomForPeriods a R D L C (max B F) δ ν K 𝒱 H)
    (hold : OldPeriods X w γ R 𝒱 S H e K M U L C ν) :
    OldSteps X w R 𝒱 S H e K M U (stepCost a L (max B F) C C K) ν := by
  have hc := h.setup.ready.ready.clock
  have hbox := h.boxes w hw 0
  have hB : 0 ≤ max B F := (zero_le_one.trans hbox.box).trans (le_max_left ..)
  refine ⟨hold.det,?_⟩
  intro h₀ hlt s n N
  obtain ⟨u,Q,hu,hv,hperiod⟩ := hold.edges h₀ hlt
  refine ⟨u,hu,fun j hj => (hv j hj).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (hc.errpos _).le),?_⟩
  intro i hi j hj
  obtain ⟨ht,hl,hg,hγ⟩ := label_test (h.boxes w hw) (le_max_left ..) (le_max_right ..) hs.2 i
  obtain ⟨hp,hp',hclose,hU⟩ := hperiod j hj
  have hstep : NewStep a R β (γ (w i)) (w i) L (max B F) C (err 𝒱 R a (h₀/4)) i.1
      (h₀/4) (ofPairOp ((connectionPeriod X w R h₀ (u j) ((j:ℤ)-n)).U
        (w i / Damping.Waits.freq R a (h₀/4)))) (U i (s+j)) :=
    ⟨ht,_,Q j,hp,hp',hclose,rfl,hU i hi⟩
  obtain ⟨h₁,h₂⟩ := ((mem_bands_iff ..).mp hi).1
  rw [norm_sub_rev]
  exact hstep.bound hc hL hB hbox.upper hl hg hγ (h₁.trans (Nat.le_succ _))
    (h₂.trans (Nat.le_succ _)) le_rfl C

end Kirchhoff.Unified.Select
