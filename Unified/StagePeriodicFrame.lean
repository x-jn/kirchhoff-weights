module

public import Unified.StagePeriodicInitial
public import Unified.StagePeriodicReflect
public import Unified.StagePeriodicGate
public import Weights.CutMovingMarks

@[expose] public section

/-!
# Returning to the same mark in the forecast clock

The end velocity of the periodic orbit agrees with the launch
velocity. The physical frequency in the source clock is used to
turn that velocity into a section derivative.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Forecast.Native Damping.Arcs Loss
open Damping.Transfer.Modal (relative)
open Forecast (speed)

variable {σ : Type} {p M n s f : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {g : Forecast.Start} {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → ℝ × ℝ}
    {a R μ H T m ν w P D : ℝ} {ω : Label → ℝ} {τ : ℕ → ℝ}
    {z : Pair} {q : Data} {B : MarkTemplates.Return} {ε : Fin 2 → ℝ}

theorem periodic_of_mark
    (ha : 0 < a) (hn : n = M ∨ n = M+1)
    (hε : ∀ i, ε i ^ 2 = 1) (h₀ : ε 0 = 1)
    (hM : Weights.CutReference.MarkAt B q z D)
    (hq : q.1 = c.forecastParam g s) (hr : q.2 = pairRates ω R a n)
    (ho : c.forecastOrbit g s = (orbit n q z D).readAt (speed a M n))
    (hH : 1 ≤ H) (hT : 0 ≤ T) (hβ : 0 < q.1.1)
    (hb : q.1.1 ≤ H) (hk : 1 ≤ H * q.1.1) (he : q.1.2 ≤ H)
    (hf : ∀ i ∈ activeAt M, |relative a R (M/4) ω i| ≤ H)
    (hs : ∀ i ∈ activeAt M, relative a R (M/4) ω i ^ 2 ≤ H)
    (hl : c.omitted s = low n) (hl' : c.omitted (s+1) = low n)
    (hm : m ≤ z.2 0) (hν : 3*ν ≤ relative a R (M/4) ω (low n) * z.2 0)
    (hg : Gate T (τ s) w 1 ν) (ht : |D/speed a M n - τ s| < w)
    (hd : ceiling H * activeSpeed (ceiling H) T * w ≤ ν)
    (hx : ∀ e : Fin (M+1), ∀ i : c.Time e, e.val = M → c.stamp e i = s →
      ∀ k : c.Axis e, ‖φ e i.val q.1 k - initial n (Modal.reflectPairs ε z) (c.label e i k)‖ ≤
        P * (modelGap μ f s + (Damping.Waits.freq R a (M/4))⁻¹)) :
    Nonempty (c.Periodic g φ a R μ H T m ν w P ω (fun _ => 1) τ f s) := by
  have hu : supportAt n ⊆ activeAt M := fun _ => Forecast.support_mem hn
  let z₀ := Modal.reflectPairs ε z
  obtain ⟨hsec,hper⟩ := signed_mark (q := q) hε h₀ hM.section_mem hM.periodic
  rw [← signed_low h₀ z] at hm hν
  have hbnd := read_bounded (D := D) (z := z₀) ha hn hr hH hT hβ hb hk hf hs
    (hsec.2.2.trans_le he)
  have hχ : 0 < speed a M n := pow_pos ha _
  have hD := returned n hχ hper
  have hz := initial_eq n z₀ q (speed a M n) D (low n)
  rw [initial,ite_eq_left (low_support n)] at hz
  refine ⟨⟨pad (supportAt n) (readX q z₀ (speed a M n)),
    pad (supportAt n) ((orbit n q z₀ D).readAt (speed a M n)).v,
    by rw [← hq]; exact hbnd,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [← hq,pad_energy hu,read_energy]
    exact hsec.2.2
  · rw [hl]
    exact (congrArg Prod.fst hz).trans hsec.1
  · rw [hl,one_mul]
    exact hm.trans_eq (congrArg Prod.snd hz).symm
  · rw [hl',ho]
    refine periodic_gate hbnd (by rw [Cascade.active_card]; split <;> decide)
      (hu (low_support n)) hg ht ((congrArg Prod.fst hD).trans hsec.1) ?_ hd
    rw [one_mul]
    exact hν.trans_eq (congrArg (relative a R (M/4) ω (low n) * ·)
      (congrArg Prod.snd hD).symm)
  · intro e i he hi k
    rw [initial_eq,← hq]
    exact hx e i he hi k
  · intro t _
    rw [pad_stiffness hu,← hq,read_coeff n q z₀ D,ho]
    exact signed_coeff hε n q z D _ t
  · intro t _ i _
    rw [ho]
    exact signed_v hε n q z D _ t i

end Kirchhoff.Unified.Stage.Restore.Clock
