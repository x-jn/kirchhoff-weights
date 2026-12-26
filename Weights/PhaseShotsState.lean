module

public import Weights.PhaseShots
public import Weights.PhaseInduction
public import Unified.ForecastRestored
public import Unified.RestoreBands

@[expose] public section

/-!
# The actual finite orbit as the induction state

Both pieces of information for the next extension come from the same
shot. The terminal physical pairs feed the prediction. The reduced
transfers of that shot are read at every tested physical frequency,
including labels not yet carried by the finite support.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Unified Unified.Stage
open Unified.Stage.Restore (Clock)

abbrev clockAt {σ : Type} (p M : ℕ) (S H : ℕ → ℝ) (e : ℕ → ℕ)
    (tag : ℕ → σ) : Clock σ p M :=
  ⟨tag,S,H,outgoing S H e⟩

abbrev OrbitShot {σ : Type} (p : ℕ) [NeZero p] (a R β α μ E d T : ℝ) (γ : ℝ → ℝ)
    (S H : ℕ → ℝ) (idx : Modes) (M : ℕ) (e : ℕ → ℕ) (tag : ℕ → σ) :=
  (clockAt p M S H e tag).Shot a R β α μ E d T (carrier idx) (drag β γ idx)

inductive History (σ : Type) (p : ℕ) [NeZero p]
    (a R β α μ E d T : ℝ) (γ : ℝ → ℝ) (S H : ℕ → ℝ) (idx : Modes) : ℕ → Type where
  | empty : History σ p a R β α μ E d T γ S H idx 0
  | solved {M : ℕ} (e : ℕ → ℕ) (tag : ℕ → σ)
      (y : OrbitShot p a R β α μ E d T γ S H idx (M+1) e tag) :
      History σ p a R β α μ E d T γ S H idx (M+1)

variable {σ : Type} {p : ℕ} [NeZero p]
    {a R β α μ E d T : ℝ} {γ : ℝ → ℝ} {idx : Modes}
    {S H : ℕ → ℝ} {M : ℕ}

local notation "Hist" => History σ p a R β α μ E d T γ S H idx

namespace History

def extras : {M : ℕ} → Hist M → ℕ → ℕ
  | _, .empty => 0
  | _, .solved e _ _ => e

def transfer : {M : ℕ} → Hist M → Label → ℕ → Op
  | _, .empty => fun _ _ => 1
  | M+1, .solved e tag y =>
    (clockAt p (M+1) S H e tag).reduced a R β (carrier idx) (drag β γ idx) y.r

def terminal : {M : ℕ} → Hist M → Forecast.State Label
  | _, .empty => Forecast.empty E
  | M+1, .solved e tag y =>
    Forecast.terminal (clockAt p (M+1) S H e tag) β y.ε y.z

theorem det (x : Hist M) (i : Label) (s : ℕ) : (x.transfer i s).det = 1 := by
  cases x with
  | empty =>
    change LinearMap.det ((1 : Op).toLinearMap) = 1
    rw [ContinuousLinearMap.toLinearMap_one,map_one]
  | solved _ _ y => exact y.launch.reduced_det y.stop i s

theorem shot (x : Hist M) (hm : 0 < M) :
    ShotAt σ p a R β α μ E d T γ S H idx M (outgoing S H x.extras) := by
  cases x with
  | empty => exact (Nat.lt_irrefl _ hm).elim
  | solved e tag y => exact ⟨tag,⟨y⟩⟩

theorem small (x : Hist M) :
    ∀ i ∈ Forecast.incomingPassive M, ‖x.terminal.z i‖ ≤ Forecast.sizes α S i := by
  cases x with
  | empty => simp [Forecast.incomingPassive,Restore.support]
  | solved e tag y =>
    exact Forecast.terminal_small _ y.equations.agrees y.small β y.ε

def losses : {M : ℕ} → Hist M → ℕ → ℝ
  | _, .empty => 0
  | M+1, .solved e tag y =>
    (clockAt p (M+1) S H e tag).cost a R (drag β γ idx) y.r

theorem energy (x : Hist M) :
    x.terminal.energy = Damping.Extension.update E x.losses (middle S H x.extras M) := by
  cases x with
  | empty => simp [terminal,Forecast.empty,Damping.Extension.update]
  | solved e tag y => exact Forecast.terminal_energy _ y.equations y.first y.ε

variable {r : HalfStay.Route} {K : ℕ} {η B q δ : ℝ} {D : ℕ → ℝ}

/-- Include any extra analytic invariants of the physical shooting
problem. Clock agreement is enforced by the state itself. -/
def valid (good : ∀ M, Hist M → Prop) (M : ℕ) (e : ℕ → ℕ) (x : Hist M) :=
  x.extras = e ∧ good M x

def steps (good : ∀ M, Hist M → Prop) (r : HalfStay.Route) (K : ℕ)
    (B q δ η : ℝ) (D : ℕ → ℝ) (x : Hist M) : Prop :=
  Advance (withReturns (valid good) (fun _ y => y.transfer) r S H K B q δ D)
    (fun _ _ _ _ _ => True) (fun _ y => y.transfer) r S H K η D M x.extras x

theorem shoot (good : ∀ M, Hist M → Prop) (h₀ : good 0 .empty)
    (hs : ∀ M (x : Hist M), good M x → (∀ j, x.extras j ≤ width K) →
      RoutePass r S H x.extras x.transfer K M (reserve η D M) →
      RegularPath r S H x.extras K M x.transfer B q (allowance δ D M) →
      steps good r K B q δ η D x) :
    PrefixShots σ p a R β α μ E d T (width K) γ S H idx := by
  apply prefix_shots (r := r) (η := η) (D := D)
    (withReturns (valid good) (fun _ y => y.transfer) r S H K B q δ D)
    (fun _ _ _ _ _ => True) (fun _ y => y.transfer) .empty
    ⟨⟨rfl,h₀⟩,RegularPath.initial (det _)⟩
  · rintro m e x ⟨⟨he,hx⟩,ht⟩ ha hp
    subst e
    exact hs m x hx ha hp ht
  rintro n hn e x ⟨⟨he,_⟩,_⟩
  subst e
  exact x.shot (by omega)

end History
end Kirchhoff.Weights.Phase
