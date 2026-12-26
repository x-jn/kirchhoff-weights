module

public import Unified.BootstrapPhysical
public import Unified.RestoreGates
public import Unified.SelectPrior
public import Unified.TrialBudget
public import Damping.SparseGeometry

@[expose] public section

/-!
# From the tests of the actual orbit to its endpoint products

All labels are tested. In particular the transfers of a mode that
is still outside the support are evaluated on the same coefficient.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates Cascade.PassiveRoute
open Weights.Inverse (BandsClose)
open Weights.Coupled Weights.Phase Weights.CutReference Restore

variable {p M K : ℕ} [NeZero p] {c : Clock Bool p M}
    {a f g β E R α A T H N C κ δ D₀ μ ρ τ θ μ₀ ξ ν Δ Z B₁ F W J Y : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {u : Param p} {hf : ∀ v, (P v).b.frame = CutFrame.frame v}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {U : ℕ → ℝ} {z : c.Path}
    {r : Restore.Run} {e : ℕ → ℕ} {l : Select.Levels} {q : Passive.Constants}

theorem Dynamics.actual_bands
    (h : Dynamics c a R α β E A T U ω (dragOf β ω γ) 1 z r)
    (hc : CutAssembly.selectedFamily P B δ D₀ μ (factors u) hf)
    (htag : c.tag = tags (EdgeTypes.signs P)) (ho : c.out = Weights.Phase.outgoing c.short c.long e)
    (he : ∀ j, e j ≤ width K)
    (hh : Select.Known X K u l θ μ₀ ξ ν α Δ Z R U c.short c.long B₁ F W J Y q ρ τ γ)
    (hw : ∀ i, |ω i - R * Ω a f g (factors u) i| ≤ Δ)
    (hprep : Prepared (itinerary P (factors u)) K) (hK : 2 ≤ K)
    (hθ : 0 ≤ θ) (hκ : θ ≤ κ) (hL : 1 ≤ N) (hH : H ≤ N) (hC : 0 ≤ C)
    (hroom : Select.RoomForPeriods a R Δ N C (max B₁ F) ξ ν K U c.long)
    (hp : Select.StoppedPeriods X c ω R U e r H N C ν)
    (ht : RoutePass (itinerary P (factors u)) c.short c.long e
      (c.reduced a R β ω (dragOf β ω γ) r) K M l.η) :
    BandsClose c.m (periodTable β E a f g (factors u) y B false)
      (periodTable β E a f g (factors u) y B true)
      (c.bandsAt a R β ω (dragOf β ω γ) e K r) κ := by
  have hreg := hh.clock_regular hw ho he h.launched h.stopped (fun _ => rfl) hL hH hC hroom hp
  have h₀ := hh.setup.ready
  have hfull := hreg.mono (half_le_self h₀.tolerance.le)
  have hbands := (h₀.ready.regular _ _ _ hfull).2 ht
  obtain ⟨hl,hr⟩ := c.selected_periods htag hc
  exact relax_bands (c.bandProducts_close hprep hK hθ hbands
    (fun i _ => h.launched.reduced_det h.stopped i) hc.profiles.hyper_left
    hc.profiles.hyper_right hl hr) hκ

end Kirchhoff.Unified.Stage.Bootstrap
