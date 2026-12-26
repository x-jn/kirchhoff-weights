module

public import Unified.BootstrapOrbitBands
public import Unified.BootstrapOrbitPrepare
public import Weights.PhaseCalendar

@[expose] public section

/-!
# A priori improvement on an actual finite signed solution

The only phase hypotheses here are the scalar tests at the chosen
level and the terminal lines computed on the run itself. The common
input constants carry no estimates on that run.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors Cascade.MarkTemplates
open Cascade.PassiveRoute Weights.Coupled Weights.Phase Weights.CutReference
open Weights.Inverse (OnLines)
open Restore Metric Damping.Sparse Damping.Transfer.Modal

variable {p M K : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E R α A F H T d ν D δ D₀ μ J ξ C B₀ ψ ρ L η Δ σ κ γ₀ : ℝ}
    {θ μ₀ Z B₁ F₁ W J₁ Y ρ₁ L₁ χ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {u : Param p} {hf : ∀ v, (P v).b.frame = CutFrame.frame v}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {U : ℕ → ℝ} {z : c.Path} {r : Restore.Run}
    {e : ℕ → ℕ} {l : Select.Levels} {q : Passive.Constants}
    {v : OrbitBudget a β E A H T δ d J ρ η}

local notation "b₀" => factors u
local notation "P₀" => signedTable c.m b₀ X hf
local notation "F₀" => periodTable β E a f g b₀ y B false
local notation "G₀" => periodTable β E a f g b₀ y B true

theorem Dynamics.improve
    (h : Dynamics c a R α β E A T U ω (dragOf β ω γ) 1 z r)
    (hs : v.Large R α ψ L D Δ (max B₁ F₁) σ K (width K) U c.short c.long)
    (hc : CutAssembly.selectedFamily P B δ D₀ μ b₀ hf)
    (hb : ∀ k : EdgeTypes.K p Bool, Ideal.Bounds (base β E a f g b₀ k) H ξ)
    (hw : Ideal.Aperture D₀ H T δ d ν ξ)
    (hu : Arc.Uniform β E H T δ ν d δ γ₀ B₀ ψ)
    (hsrc : Clock.Sources P b₀ hf χ) (hψ : (β+3)*ψ ≤ χ)
    (hcal : Calibrated X ρ L H T J)
    (hz : ∀ j, Profile.factors b₀ j ∈ closedBall 1 ρ)
    (hsign : ∀ j t, EdgeTypes.signs P j t 0 = 1)
    (hD : 0 ≤ D) (hα : α ≤ ρ)
    (hprep : Prepared (itinerary P b₀) K) (hK : 2 ≤ K)
    (hθ : 0 ≤ θ) (hκ : θ ≤ κ)
    (hknown : Select.Known X K u l θ μ₀ σ η α Δ Z R U c.short c.long B₁ F₁ W J₁ Y q ρ₁ L₁ γ)
    (hρ : ρ₁ ≤ ρ)
    (hfreq : FrequencyBox a R β A F H ω γ U c.short c.long)
    (hω : ∀ i, |ω i - R * Ω a f g b₀ i| ≤ Δ)
    (hΔ : Δ ≤ J) (hU : ∀ j, Δ ≤ U j)
    (htag : c.tag = tags (EdgeTypes.signs P)) (ho : c.out = Weights.Phase.outgoing c.short c.long e)
    (he : ∀ j, e j ≤ width K)
    (hi : Improves c a R α β E f g A T B₀ κ D C b₀ (signedCut P) F₀ G₀ U P₀)
    (hg : OnGate c P b₀ hf d r)
    (ht : RoutePass (itinerary P b₀) c.short c.long e
      (c.reduced a R β ω (dragOf β ω γ) r) K (M+1) l.η)
    (hl : OnLines c.m I F₀ G₀ (c.bandsAt a R β ω (dragOf β ω γ) e K r)
      (target c β 1 z P₀) z.1)
    (hy : bound c a R α β U 1 z P₀ D) :
    bound c a R α β U 1 z P₀ C := by
  have hp : Allowed c.short c.long (width K) c.out :=
    ho.symm ▸ common_allowed c.short c.long he
  have ha := hs.opens.physical.apos
  obtain ⟨hreg,hext,_⟩ := signed_estimates (L := c.m) hcal.room ha hf hz hsign
    (fun _ => by rw [← htag]; rfl) hα
  have hr : Regular P₀ I α L (closedBall (β,E) v.η) := fun e i j p h₁ p' h₂ =>
    hreg e i j p (closedBall_subset_closedBall v.inside h₁)
      p' (closedBall_subset_closedBall v.inside h₂)
  have hx : ExternalSize P₀ I ρ L (closedBall (β,E) v.η) := fun e i j hj p h₁ =>
    hext e i j hj p (closedBall_subset_closedBall v.inside h₁)
  have hrel := relative_error hs.opens.physical.toSchedule hU hω
  have hdef := h.defect hs.opens hp hc hb hw hsrc hu hψ hfreq
    (fun n i _ => hrel n i) hg hD v.room.le hr (signed_nominal hcal.room ha hf hz c.m) hy
  have hperiods := h.stopped_periods hs hp hc hb hw hu hfreq (fun n i _ => hrel n i)
    hD hr hx hcal hz hknown.setup.fpos hknown.setup.ordered (fun i => (hω i).trans hΔ)
    (fun j => closedBall_subset_closedBall hρ (hknown.setup.quad ω hω j)) ho hg hy
  have hV : 0 ≤ v.cost D :=
    (variation_nonneg ha hs.opens.physical.beta hs.opens.physical.coefficient hs.opens.time E).trans
      (le_max_left ..)
  have hbands := h.actual_bands hc htag ho he hknown hω hprep hK hθ hκ
    v.modal.large v.control hV hs.test hperiods ht
  exact hi _ _ _ _ _ h hdef _ hbands (c.bandProducts_fixed e K _) hl hy

end Kirchhoff.Unified.Stage.Bootstrap
