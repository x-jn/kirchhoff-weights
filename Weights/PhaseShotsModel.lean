module

public import Weights.PhaseShotsState
public import Unified.SelectModel

@[expose] public section

/-!
# Choosing and correcting the next count from the physical state

The solver sees the old prepared bands and a single new proposal. It
can use the trial estimates before finding a fixed point. Only the
actual shot and its distance from that proposal enter the induction.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.History

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors
open Unified Unified.Stage Unified.Select
open Weights.CutReference Weights.Coupled Modal.Mark
open Forecast (Parameter Orbit)

variable {σ : Type} {p k : ℕ} [NeZero p] [NeZero k]
    {a f g R β α μ E d T : ℝ} {γ : ℝ → ℝ} {idx : Modes}
    {V S H : ℕ → ℝ} {M K n : ℕ} {b : Levels} {r : HalfStay.Route}
    {θ δ ν D Z W L : ℝ} {𝒱 : Set Key} {B : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {τ : Key → ℝ} {P : CutAssembly.System a f g β E y τ}
    {m : MovingMarks β E B 𝒱 y τ} {X : Four m P} {z : Values k}
    {Q : Set Parameter} {A A' : Parameter → Orbit Label}

local notation "Hist" => History σ p a R β α μ E d T γ S H idx
local notation "Rdy" =>
  AtScale r K (models X) (targetModels X) (β,E) a f g z b θ μ δ ν α D Z R V S H
local notation "fees" => b.charges a R α V S H K Z

def proposal (x : Hist M) (X : Four m P) (z : Values k) (K : ℕ)
    (A A' : Parameter → Orbit Label) : ℕ → Label → ℕ → Op :=
  transfers X z (carrier idx) R M (middle S H x.extras M) x.transfer
    (readings a R β (carrier idx) γ K M A A' x.terminal)

structure Previous (r : HalfStay.Route) (K : ℕ) (b : Levels) (θ δ Z : ℝ)
    (V : ℕ → ℝ) (x : Hist M) : Prop where
  allowed : ∀ j, x.extras j ≤ width K
  passed : RoutePass r S H x.extras x.transfer K M
    (reserve b.η (b.charges a R α V S H K Z) M)
  regular : RegularPath r S H x.extras K M x.transfer b.C b.q
    (allowance δ (b.charges a R α V S H K Z) M)
  localBound : LocalBounds r S H x.extras K M x.transfer b.A
  prepared : PreparedBands r S H x.extras K M x.transfer b.G b.c θ μ

theorem previous (h : Rdy) {x : Hist M} (he : ∀ j, x.extras j ≤ width K)
    (hp : RoutePass r S H x.extras x.transfer K M (reserve b.η fees M))
    (hu : RegularPath r S H x.extras K M x.transfer b.C b.q (allowance δ fees M)) :
    Previous r K b θ δ Z V x := by
  obtain ⟨hl,hp'⟩ := h.ready.regular _ _ _ (hu.mono (h.half.allowance_bounds M).2)
  exact ⟨he,hp,hu,hl,hp' (Pass.weaken hp (h.ready.loss.bounds M).1)⟩

def Corrects (good : ∀ M, Hist M → Prop) (V : ℕ → ℝ) (K : ℕ)
    (Z : ℝ) (x : Hist M) (U : Label → ℕ → Op) (n : ℕ) : Prop :=
  let e := schedule S H x.extras M n
  ∃ (tag : ℕ → σ) (y : OrbitShot p a R β α μ E d T γ S H idx (M+1) e tag),
    good (M+1) (.solved e tag y) ∧
    StepClose a R α V S H e K M U ((clockAt p (M+1) S H e tag).reduced
      a R β (carrier idx) (drag β γ idx) y.r) Z

def CanCorrect (good : ∀ M, Hist M → Prop) (r : HalfStay.Route) (K : ℕ) (b : Levels)
    (θ δ Z : ℝ) (V : ℕ → ℝ) (x : Hist M) (U : ℕ → Label → ℕ → Op) : Prop :=
  let d := b.charges a R α V S H K Z
  ∀ n, Selected r S H x.extras K M x.transfer U b.η (reserve b.η d M) n →
    Protected r a R α V S H x.extras K M n x.transfer (U n) b.η d
      b.C b.q δ b.A b.G b.c θ μ Z →
    Corrects good V K Z x (U n) n

theorem advance (h : Rdy) (hw : ∀ i, |carrier idx i - R * Ω a f g z i| ≤ D)
    {good : ∀ M, Hist M → Prop} {x : Hist M} (hx : Previous r K b θ δ Z V x)
    (hm : Forecast.Model a R α β E W L ν V S H (carrier idx) γ K (width K) M Q A A' x.terminal)
    (solve : CanCorrect good r K b θ δ Z V x (x.proposal X z K A A')) :
    steps good r K b.C b.q δ b.η fees x := by
  obtain ⟨n,hs,hmodel⟩ := h.model hw hx.allowed hx.passed hx.regular hm
  refine advance_protected (valid good) (fun _ _ _ _ _ => True) (fun _ y => y.transfer)
    h.ready.clock h.setup.localBound h.correction h.setup.ends h.ready.loss h.half rfl
    h.ready.regular hs hmodel ?_
  intro hprot
  obtain ⟨tag,y,hy,hclose⟩ := solve n hs hprot
  exact ⟨.solved _ tag y,⟨rfl,hy⟩,trivial,det _,hclose⟩

theorem shoot_at_scale (h : Rdy) (hw : ∀ i, |carrier idx i - R * Ω a f g z i| ≤ D)
    (good : ∀ M, Hist M → Prop) (h₀ : good 0 .empty)
    (predict : ∀ M (x : Hist M), good M x → Previous r K b θ δ Z V x →
      ∃ (W L : ℝ) (Q : Set Parameter) (A A' : Parameter → Orbit Label),
        Forecast.Model a R α β E W L ν V S H (carrier idx) γ K (width K) M Q A A' x.terminal ∧
        CanCorrect good r K b θ δ Z V x (x.proposal X z K A A')) :
    PrefixShots σ p a R β α μ E d T (width K) γ S H idx := by
  refine shoot (r := r) (B := b.C) (q := b.q) (δ := δ) (η := b.η) (D := fees)
    good h₀ ?_
  intro M x hg he hp hu
  have hx := previous h he hp hu
  obtain ⟨_,_,_,_,_,hm,hs⟩ := predict M x hg hx
  exact advance h hw hx hm hs

end Kirchhoff.Weights.Phase.History
