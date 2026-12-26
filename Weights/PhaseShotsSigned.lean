module

public import Unified.SelectSigned
public import Unified.BootstrapNew

@[expose] public section

/-!
# Matching the selected model and the reduced trial on the signed clock

Each strict new step has a signed position with a successor. The
forecast is read at that position. No transfer at the terminal point
of the extended array occurs in this comparison.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors
open Unified Unified.Stage Unified.Select
open Weights.CutReference Weights.Coupled Modal.Mark
open Forecast (Parameter Orbit State)
open Unified.Stage.Restore (Clock Run support)
open Damping.Arcs (stiffness Control)
open Gevrey.Averaging (Admissible)
open Old (Period)

variable {σ : Type} {p k : ℕ} [NeZero p] [NeZero k]
    {a f g R β α μ E : ℝ} {γ : ℝ → ℝ} {w δ₀ : Label → ℝ}
    {V : ℕ → ℝ} {M K n s : ℕ} {b : Levels}
    {θ δ ν D Z W L B F J Y ρ τ : ℝ} {𝒱 : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {u : Key → ℝ} {P : CutAssembly.System a f g β E y u}
    {m : MovingMarks β E B₀ 𝒱 y u} {X : Four m P} {z : Param k}
    {Q : Set Parameter} {q : Passive.Constants} {A A' : Parameter → Orbit Label}
    {c : Clock σ p (M+1)} {e : ℕ → ℕ} {U : Label → ℕ → Op} {t : State Label}
    {r : HalfStay.Route} {η level : ℝ} {i : Label}

theorem signed_locate (hl : c.center M ≤ s) (hr : s < c.N) :
    ∃ d d' : c.Time (Fin.last M), d'.val = d.val+1 ∧ c.stamp (Fin.last M) d = s := by
  obtain ⟨l,d,d',hs,hd⟩ := c.locate hr
  have ho := c.owner_eq (c.stamp_mem l d).1 (c.stamp_lt hd)
  rw [hs] at ho
  have h : l = Fin.last M := Fin.ext (ho.symm.trans (c.owner_eq hl hr))
  subst l
  exact ⟨d,d',hd,hs⟩

def signedPeriod (X : Four m P) (w : Label → ℝ) (R : ℝ) (γ : ℝ → ℝ) (K M n : ℕ)
    (A A' : Parameter → Orbit Label) (t : State Label) (j : ℤ) : Period :=
  let g := candidateStart a R β w γ K M A A' t
  let v := Forecast.parameter (Restore.passive (M+1) M) β (g.state n (j+(n:ℤ)).toNat)
  connectionPeriod X w R M v j

local notation "Tprop" => transfers X (factors z) w R M (middle c.short c.long e M) U
  (readings a R β w γ K M A A' t)
local notation "Rdy" => Setup X K z b θ μ δ ν α D Z R V c.short c.long B F W J L Y q Q ρ τ

theorem signed_proposal (h : Rdy)
    (hw : ∀ i, |w i - R * Ω a f g (factors z) i| ≤ D)
    (hm : Forecast.Model a R α β E W (J*L) ν V c.short c.long w γ K (width K) M Q A A' t)
    (hs : Selected r c.short c.long e K M U Tprop η level n)
    (hc : c.out = outgoing c.short c.long (schedule c.short c.long e M n))
    (d : c.Time (Fin.last M)) (i : Label) :
    Tprop n i (c.stamp (Fin.last M) d) =
      ofPairOp ((signedPeriod X w R γ K M n A A' t d.val).U
        (w i / Damping.Waits.freq R a (M/4))) := by
  obtain ⟨he,hj,ht⟩ := hs.stamp hc d
  have hstep := h.step_period hw hm hs.mem U e i ht
  rw [hj] at hstep
  rw [he]
  simp only [signedPeriod,source_parameter]
  exact hstep

variable {G H L' C : ℝ} {x : c.Path} {y₀ : Run} {ε : ℕ → ℝ}

theorem signed_new_step (h : Rdy)
    (hw : ∀ i, |w i - R * Ω a f g (factors z) i| ≤ D)
    (hm : Forecast.Model a R α β E W (J*L) ν V c.short c.long w γ K (width K) M Q A A' t)
    (hs : Selected r c.short c.long e K M U Tprop η level n)
    (hc : c.out = outgoing c.short c.long (schedule c.short c.long e M n))
    (hl : c.Launched a R β w δ₀ ε x y₀) (ht : c.Stopped a R w ε y₀)
    (hb : c.center M ≤ s) (hend : s < c.N)
    (hδ : δ₀ i = Real.sqrt β * γ (w i)) (htest : Passive.Test a R β (γ (w i)) (w i) G i.1)
    (hctrl : Control H (y₀.T s) (stiffness (support (M+1)) β (y₀.x s)))
    (hh : H ≤ L') (hd : Admissible L' (y₀.D s))
    (hstep : ∀ d d' : c.Time (Fin.last M), d'.val = d.val+1 → c.stamp (Fin.last M) d = s →
      let p₀ := signedPeriod X w R γ K M n A A' t d.val
      Period.Valid L' p₀ ∧
      Period.Close p₀ (Damping.Transfer.physical (stiffness (support (M+1)) β (y₀.x s)) (y₀.D s))
        (C * c.trialWeight a R α V K s)) :
    NewStep a R β (γ (w i)) (w i) L' G C (c.trialWeight a R α V K s) i.1 (M/4)
      (Tprop n i s) (c.reduced a R β w δ₀ y₀ i s) := by
  obtain ⟨d,d',hd',he⟩ := signed_locate hb hend
  obtain ⟨hv,hp⟩ := hstep d d' hd' he
  have hmodel := signed_proposal h hw hm hs hc d i
  rw [he] at hmodel
  rw [hmodel]
  exact Clock.new_step hl ht hend hb hδ htest hv hctrl hh hd hp

end Kirchhoff.Weights.Phase
