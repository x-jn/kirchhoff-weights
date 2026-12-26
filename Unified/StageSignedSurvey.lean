module

public import Unified.StagePassageSurvey
public import Unified.StagePeriodicSigned
public import Damping.SparseFactory

@[expose] public section

/-!
# All measurements from the accepted trial box

This is prior to construction of the passive bands of the new
trial. In particular none of the measurements presupposes a
passive or energy update bound on that trial.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Damping.Sparse (valid_of_passage runTrace FrequencyBox FourthBound)
open Damping.Transfer.Modal (Trace)
open Cascade Cascade.Factors Cascade.EdgeTypes Forecast.Native Damping.Arcs Finset Metric
open Cascade.MarkTemplates (Key Return)
open Weights.CutReference (MovingMarks Room Four)
open Loss (modelGap)

variable {p M K W : ℕ} [NeZero p]
    {a R f g β E ρ μ H T m ν w C A L ξ η δ : ℝ} {ω : Label → ℝ} {τ : ℕ → ℝ}
    {B : Fin 4 → Return} {V : Set Key} {y : Key → Pair} {T₀ : Key → ℝ}
    {u : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four u P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {γ : ℝ → ℝ} {v : Forecast.State Label} {U S₀ H₀ : ℕ → ℝ} {out : ℕ → ℕ}

local notation "c₀" => signedClock P p (M+1) S₀ H₀ out
local notation "φ₀" => (fun e => signedValue b X hf (Cascade.UniformInverse.Layout.kind (Clock.m c₀) e))
local notation "flight₀" => Clock.center c₀ M + Clock.out c₀ M
local notation "A₀" => Forecast.Native.physical u a f g ω R
local notation "candidate₀" => Select.candidateStart a R β ω γ K M (A₀ M) (A₀ (M+1)) v

variable {κ : Loss.Compact} {l : Loss.Input} {q : Passive.Constants}
    {α D C₀ J L₀ B₀ G' c₁ A₁ Z₀ ψ F d₀ T' G₀ : ℝ}
    {Y : Label → ℕ → ℝ × ℝ} {loss : ℕ → ℝ} {prior : Trace Label}

local notation "box₀" => Clock.forecastBox c₀ candidate₀ Y φ₀ a R α μ κ.leading q.J E U K loss
local notation "ball₀" => closedBall (β,E) ρ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 450000 in
theorem signed_survey
    (hprimary : Loss.Primary κ a H T m ν D C η C₀)
    (hsecondary : Loss.Secondary κ l q a H T m ν C C₀ μ J L₀ B₀ G' c₁ A₁ Z₀ K)
    (hu : Passive.Uniform q a R α μ U S₀ H₀ K W)
    (hm : 0 < m) (hD : ceiling H ≤ D) (hT : T ≤ D)
    (hshift : Bootstrap.ShiftReady a R α β U S₀ H₀)
    (hr : Room X ρ C) (hp : Patches u a f g ρ) (hμ : μ ≤ ρ)
    (hF : 0 < f) (hfg : f < g)
    (hsmall : 1 / R ≤ ρ) (hb : ∀ j, Profile.factors b j ∈ closedBall (1 : Profile.Quad) ρ)
    (hw : ∀ i, |ω i - R * Ω a f g b i| ≤ 1)
    (hquad : Select.actualQuad a f g ω R M ∈ closedBall (1 : Profile.Quad) ρ)
    (hsign : ∀ j d, signs P j d 0 = 1)
    (hpar : ∀ j, ∀ q ∈ region a f g β E ρ j, 1 ≤ H*q.1.1 ∧ q.1.1 ≤ H ∧ q.1.2 ≤ H)
    (hvel : ∀ j, ∀ q ∈ region a f g β E ρ j, m ≤ (u.state (vertex a f g j) q).2 0)
    (hν : 3*ν ≤ L⁻¹*m)
    (hwidth : ceiling H * activeSpeed (ceiling H) T * w ≤ ν)
    (ht : TimerAt X ρ μ w δ η 1 R)
    (hξ : ξ ≤ δ) (hδ : δ ≤ ρ)
    (hτ : (c₀).Centers P b hf τ)
    (h : Forecast.Model a R α β E D G₀ ξ U S₀ H₀ ω γ K W M ball₀ (A₀ M) (A₀ (M+1)) v)
    (hmarks : ∀ j : Bool, Forecast.Marked (A₀ (M+j.toNat)) ball₀ (M+j.toNat) F F)
    (hallowed : Allowed S₀ H₀ W out)
    (hx : Models (c := c₀) box₀ ((candidate₀).samples (c₀) Y E loss) α K)
    (hprev : (c₀).EarlierShot a R α μ β E d₀ T' H T w ν ω γ U 1 τ Y loss prior)
    (hfreq : FrequencyBox a R β A L H ω γ U S₀ H₀)
    (hfour : FourthBound a R α ψ S₀)
    (hψ : ψ ∈ Set.Icc 0 1) (hsmall' : H*ψ ≤ 1)
    (hboost : boost H T * (ceiling H * ψ) ≤ 1)
    {r : (box₀).box → Run}
    (ha : (c₀).Passage a R β ω (dragOf β ω γ) 1 (fun _ => T) τ
      (fun _ => w) (fun _ => ν) (fun t : (box₀).box => t.val) r)
    (hE : ∀ j, (box₀).E₀ j + (box₀).energyRad j ≤ H)
    (hmargin : ∀ t : (box₀).box, ∀ j ≤ (c₀).N, m^2 ≤ (c₀).margin β t.val j) :
    ∀ t : (box₀).box,
      (c₀).Measurements candidate₀ κ l a R α μ U K flight₀ (runTrace (c₀) β ω γ (r t)) prior := by
  have hj := hsecondary.active
  subst J
  refine survey_of_passage (c := c₀) (A := A) (L := L) (ψ := ψ) (φ := φ₀)
    (X := Y) (loss := loss) (r := r) (Q := ball₀) (Y := A₀ M) (Z := A₀ (M+1)) (u := v)
    (ω := ω) (γ := γ) (G := G₀) (ξ := ξ) (F := F) (J := q.J) (E := E)
    hprimary hsecondary hu hm hD hT hshift
    h (hmarks false) (hmarks true) (closedBall_subset_closedBall (hξ.trans hδ))
    hallowed hx hprev ha ?_ hmargin ?_
  · intro t
    exact valid_of_passage (box := box₀) ha hfreq hfour ⟨fun _ => rfl,fun _ => rfl⟩ (fun _ _ => rfl)
      (fun _ _ => by simp) hE hψ hsmall' hboost t
      (fun j hj => (sq_nonneg _).trans (hmargin t j hj.le))
  · intro j hj hgate hbox hq hgap
    exact signed_periodic (s := j) (v := v) (K := K) (out := out) hr hp hμ hF hfg hsmall hb hw hquad hsign hpar hvel hν
      hwidth ht hprimary.leading.small hξ hδ hτ hj hgate hbox hq hgap

end Kirchhoff.Unified.Stage.Restore.Clock
