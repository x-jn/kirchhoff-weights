module

public import Unified.BootstrapOrbitSample
public import Unified.SelectPrior
public import Damping.TransferReserves
public import Damping.TransferSmall

@[expose] public section

/-!
# Constants for the single-orbit argument

None of the modal and chart constants below depends on the coarse
radius, the stage count or the excess waits. The comparison cost
that enters the threshold for the phase tests may depend on D.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.MarkTemplates Weights.CutReference
open Damping.Sparse Damping.Transfer.Modal Filter
open Damping.Arcs (ceiling boost)
open scoped Topology

structure OrbitBudget (a β E A H T δ d J ρ ν : ℝ) where
  η : ℝ
  ε : ℝ
  t : ℝ
  F : ℝ
  N : ℝ
  room : 0 < η
  one : η ≤ 1
  inside : η ≤ ρ
  near : η ≤ ν/2
  gate : J*η ≤ d/4
  fourth : 0 < ε
  unit : ε ≤ 1
  small : H*ε ≤ 1
  margin : boost H T * (ceiling H * ε) ≤ 1
  tolerance : 0 < t
  tiny : Tiny H T J (H⁻¹*ρ/2) ρ d t
  modal : Damping.Transfer.Constants H T (H⁻¹*ρ/2) J F N
  floor : N⁻¹ ≤ ρ
  lower : N⁻¹ ≤ δ
  control : ceiling (Bootstrap.control a β E A) ≤ N

variable {a f g β E A H T δ d J ρ ν L : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P}

theorem orbit_budget (hc : Calibrated X ρ L H T J)
    (hδ : 0 < δ) (hd : 0 < d) (hν : 0 < ν) (A : ℝ) :
    Nonempty (OrbitBudget a β E A H T δ d J ρ ν) := by
  have hJ := zero_lt_one.trans_le hc.one
  let η := min 1 (min ρ (min (ν/2) (d/4/J)))
  have hρ := hc.room.positive
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨h₁,h₂,h₃,h₄⟩ : η ≤ 1 ∧ η ≤ ρ ∧ η ≤ ν/2 ∧ η ≤ d/4/J := by
    exact ⟨min_le_left ..,(min_le_right ..).trans (min_le_left ..),
      (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)),
      (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))⟩
  obtain ⟨ε,hε,hu,hs,hm⟩ := initial_size (T := T) (hc.margin.boxes 0).one
  have ht₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hk⟩ := (ht₀.and (hc.gates hd).2).exists
  obtain ⟨F,_,hF⟩ := hc.constants.exists
  obtain ⟨N,⟨hp,hp'⟩,hl,hb⟩ :=
    (hF.and ((eventually_ge_atTop δ⁻¹).and
      (eventually_ge_atTop (ceiling (control a β E A))))).exists
  exact ⟨⟨η,ε,t,F,N,hη,h₁,h₂,h₃,(le_div_iff₀' hJ).mp h₄,hε,hu,hs,hm,ht,hk,hp,hp',
    (inv_anti₀ (inv_pos.mpr hδ) hl).trans_eq (inv_inv _),hb⟩⟩

namespace OrbitBudget

variable {R α ψ D Δ G ξ : ℝ} {U S H₀ : ℕ → ℝ} {K W : ℕ}
    {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} (b : OrbitBudget a β E A H T δ d J ρ ν)

def cost (D : ℝ) := max (variation a β E A T) (J^2+b.F*(D+2))

structure Large (R α ψ L D Δ G ξ : ℝ) (K W : ℕ) (U S H₀ : ℕ → ℝ) : Prop where
  opens : OrbitScale a R α β E A T b.η ψ L D W U S H₀
  fourth : FourthBound a R α b.ε S
  ready : Ready a R α U S H₀ K
  calm : TameScale a R α ρ β L D (variation a β E A T) 0 b.t W U S H₀
  test : Select.RoomForPeriods a R Δ b.N (b.cost D) G ξ ν K U H₀

theorem large_scales (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hρ : α < ρ)
    (hβ : 0 < β) (hA : 0 ≤ A) (hψ : 0 < ψ) (hL : 0 ≤ L)
    (hξ : 0 < ξ) (hν : 0 < ν) (D Δ G : ℝ) (K W : ℕ) :
    ∀ᶠ R in atTop, b.Large R α ψ L D Δ G ξ K W (𝒰 R) (𝒮 R) (ℋ R) := by
  filter_upwards [orbit_scales h hα hβ hA b.modal.time b.room hψ hL E D W,
    eventually_fourth h hα b.fourth, h.ready hα K,
    tame_scales h hα hρ hβ.le hL D (variation a β E A T) 0 b.tolerance W,
    Select.room_for_periods h hξ hν Δ b.N (b.cost D) G K] with R ho hf hr ht hp
  exact ⟨ho,hf,hr,ht,hp⟩

end OrbitBudget
end Kirchhoff.Unified.Stage.Bootstrap
