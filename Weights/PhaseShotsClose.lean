module

public import Weights.PhaseShotsSigned
public import Unified.SelectKnown
public import Unified.BootstrapPhase
public import Damping.TransferFuture

@[expose] public section

/-!
# From old and new period errors to the physical step comparison

The old transfer is read from the old solved path. The candidate and
the actual trial on the last edge use the same signed coordinate.
All test frequencies are covered, including labels that have not yet
entered the finite equations.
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


variable {G : ℝ}

theorem label_test {S H : ℕ → ℝ}
    (h : ∀ M : ℕ, Forecast.EdgeBox a R β B F (max (β⁻¹) (B^2)) V S H w γ M)
    (hB : B ≤ G) (hF : F ≤ G) (hShear : (G * total a R V H)^2 ≤ (2*1)⁻¹)
    (i : Label) :
    Passive.Test a R β (γ (w i)) (w i) G i.1 ∧
    Damping.Waits.freq R a i.1 ≤ G * w i ∧ 0 ≤ γ (w i) ∧ 1 + γ (w i) ≤ V i.1 := by
  have hbox := h (introEdge i)
  have hw := hbox.schedule
  have hi : i ∈ support (introEdge i + 1) := Restore.mem_support.mpr (Nat.lt_succ_self _)
  have hp := hbox.pos i hi
  have hg := hbox.sign i hi
  have hv := hbox.drag i hi i.1 (hbox.hi i hi)
  have hl := (hbox.lo i hi).trans (mul_le_mul_of_nonneg_right hF hp.le)
  have hu := (hbox.hi i hi).trans (mul_le_mul_of_nonneg_right hB
    (Damping.Waits.freq_pos hw.rpos hw.apos _).le)
  have hG := zero_le_one.trans (hbox.box.trans hB)
  have hs := Damping.Transfer.shear_ratio_small hw hbox.upper hG hp hl hg hv hShear
  refine ⟨⟨hp,hu,Damping.Transfer.small_shear le_rfl hs,?_⟩,hl,hg,hv⟩
  have hs' := Damping.Transfer.shear_ratio_small hw (le_refl 1) hG hp hl hg hv hShear
  rw [Real.sqrt_one,one_mul] at hs'
  have hn : 2 * (γ (w i) / w i)^2 ≤ 1 := by linarith only [hs']
  rw [mul_div_assoc,mul_pow,Real.sq_sqrt hbox.beta.le,mul_left_comm]
  exact mul_le_of_le_one_right hbox.beta.le hn

local notation "Tprop" => transfers X (factors z) w R M (middle c.short c.long e M) U
  (readings a R β w γ K M A A' t)
local notation "updated" => schedule c.short c.long e M n

variable {H₀ L' C C₀ L₀ F₀ J₀ E₀ : ℝ} {x : c.Path} {y₀ : Run} {ε D' : ℕ → ℝ}

theorem signed_step_close
    (h : Known X K z b θ μ δ ν α D Z R V c.short c.long B F W J Y q ρ τ γ)
    (hw : ∀ i, |w i - R * Ω a f g (factors z) i| ≤ D)
    (hm : Forecast.Model a R α β E W (J*J) ν V c.short c.long w γ K (width K) M
      (Metric.closedBall (β,E) ρ) A A' t)
    (hs : Selected r c.short c.long e K M U Tprop η level n)
    (hc : c.out = outgoing c.short c.long updated)
    (hl : c.Launched a R β w δ₀ ε x y₀) (ht : c.Stopped a R w ε y₀)
    (hδ : ∀ i, δ₀ i = Real.sqrt β * γ (w i))
    (hB : B ≤ G) (hF : F ≤ G) (hShear : (G * total a R V c.long)^2 ≤ (2*1)⁻¹)
    (hmom : Loss.Moments a R α L₀ c.short)
    (hgain : Passive.Gains a L₀ F₀ C₀ J₀ E₀ K) (hF₀ : 0 ≤ F₀)
    (hL : 1 ≤ L') (hh : H₀ ≤ L')
    (hold : Bootstrap.OldTransfers a R α β L₀ J₀ E₀ V c.short c.long updated K M
      w (fun i => γ (w i)) y₀.D D' U (c.reduced a R β w δ₀ y₀))
    (hnew : ∀ d d' : c.Time (Fin.last M), d'.val = d.val+1 →
      let s := c.stamp (Fin.last M) d
      let p₀ := signedPeriod X w R γ K M n A A' t d.val
      Control H₀ (y₀.T s) (stiffness (support (M+1)) β (y₀.x s)) ∧
      Admissible L' (y₀.D s) ∧ Period.Valid L' p₀ ∧
      Period.Close p₀ (Damping.Transfer.physical (stiffness (support (M+1)) β (y₀.x s)) (y₀.D s))
        (C * c.trialWeight a R α V K s)) :
    StepClose a R α V c.short c.long updated K M (Tprop n)
      (c.reduced a R β w δ₀ y₀) (stepCost a L' G (C₀ * F₀) C K) := by
  have hboxes := h.boxes w hw
  have htests := label_test hboxes hB hF hShear
  have hclock := h.setup.ready.ready.clock
  have hbefore : Bootstrap.OldTransfers a R α β L₀ J₀ E₀ V c.short c.long updated K M
      w (fun i => γ (w i)) y₀.D D' (Tprop n) (c.reduced a R β w δ₀ y₀) := by
    intro i j hj s hs₁ hs₂
    have hj' := (mem_retained.mp hj).2
    have hle := hs₂.trans_le ((middle_strict c.short c.long updated).monotone hj')
    rw [hs.middles M le_rfl] at hle
    rw [hs.old i s hle]
    exact hold i j hj s hs₁ hs₂
  have hn : 0 ≤ G := zero_le_one.trans ((hboxes M).box.trans hB)
  refine hbefore.close hclock hmom hgain hF₀ hL hn (hboxes M).upper
    (fun i _ => (htests i).2.1) (fun i _ => (htests i).2.2.1)
    (fun i _ => (htests i).2.2.2) ?_
  intro i _ s hs₁ hs₂
  have hb : c.center M ≤ s := by rw [Clock.center,hc]; exact hs₁
  have hend : s < c.N := by rw [Clock.N,Clock.center,hc]; exact hs₂
  obtain ⟨d,d',hd,rfl⟩ := signed_locate hb hend
  obtain ⟨hctrl,hD,hvalid,hclose⟩ := hnew d d' hd
  have hmodel := signed_proposal h.setup hw hm hs hc d i
  rw [hmodel,← hc]
  exact Clock.new_step hl ht hend hb (hδ i) (htests i).1 hvalid hctrl hh hD hclose

end Kirchhoff.Weights.Phase
