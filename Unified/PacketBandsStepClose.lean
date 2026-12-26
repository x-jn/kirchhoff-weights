module

public import Damping.SpectralTransferSigned
public import Weights.OldPath

@[expose] public section

/-!
# Transfer comparison from normalized packet periods

On a new edge the cut is compared on the unit interval. Only the
retained edges use an estimate of the field at common physical times.
The new error is inserted before testing any external frequency.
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
    {a f g R β α μ E : ℝ} {γ : ℝ → ℝ} {w : Label → ℝ}
    {V : ℕ → ℝ} {M K n : ℕ} {b : Levels}
    {θ δ ν D Z W L B F J Y ρ τ : ℝ} {𝒱 : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {u : Key → ℝ} {P : CutAssembly.System a f g β E y u}
    {m : MovingMarks β E B₀ 𝒱 y u} {X : Four m P} {z : Param k}
    {Q : Set Parameter} {q : Passive.Constants} {A A' : Parameter → Orbit Label}
    {c : Clock σ p (M+1)} {e : ℕ → ℕ} {U : Label → ℕ → Op} {v : ℕ → ℕ → Parameter}
    {r : HalfStay.Route} {η level : ℝ}

local notation "Tprop" => transfers X (factors z) w R M (middle c.short c.long e M) U
  v
local notation "Rdy" => Setup X K z b θ μ δ ν α D Z R V c.short c.long B F W J L Y q Q ρ τ

open MeasureTheory
open Weights.Cluster (Band Packets)

variable {Ds : support (M+1) → Weights.Cluster.Param} {rs : support (M+1) → ℝ}
  {νs : ∀ j, Measure (Band (Ds j) (rs j))} [∀ j, IsProbabilityMeasure (νs j)]
  {sys : c.PacketSystem Ds rs νs} {Xs : Type*} [TopologicalSpace Xs]
  {fs : Xs → c.Path} {ks : Xs → ℕ → Packets Ds rs → ℝ}
  {Ls : ℕ → support (M+1) → ℝ} {Hs Bs Cs : ℝ}
  {A₀ L₀ C₀ G F₀ I₀ J₀ : ℝ} {Pold : ℕ → Period}

local notation "updated" => schedule c.short c.long e M n

theorem packet_path_step_of_close (h : Rdy)
    (hw : ∀ i, |w i - R * Ω a f g (factors z) i| ≤ D)
    (hm : ∀ j ≤ n+1+minimum c.short c.long (M+1), ‖v n j - (β,E)‖ ≤ ν)
    (hs : Selected r c.short c.long e K M U Tprop η level n)
    (hc : c.out = outgoing c.short c.long updated)
    (trial : sys.Trials fs ks Ls Hs Bs Cs) (x : Xs)
    (hbox : Damping.Sparse.FrequencyBox a R β A₀ L₀ C₀ w γ V c.short c.long)
    (hG : max A₀ L₀ ≤ G) (hShear : (G * total a R V c.long)^2 ≤ (2*1)⁻¹)
    (hF : 1 ≤ F₀) (hh : Damping.Arcs.ceiling Hs ≤ F₀)
    (ht : ∀ i < c.N, Admissible F₀ (sys.phaseTime (fs x) (ks x) i))
    (hU : U = Damping.Clusters.Transfer.table a R β γ w c.short c.long
      (outgoing c.short c.long e) (middle c.short c.long e M) Pold)
    (hold : ∀ s < c.center M, sys.TracksPeriod (fs x) (ks x) s F₀
      (I₀ * c.trialWeight a R α V K s) (Pold s))
    (hnew : ∀ d d' : c.Time (Fin.last M), d'.val = d.val+1 →
      let s := c.stamp (Fin.last M) d
      let p₀ := connectionPeriod X w R M (v n (d.val+(n:ℤ)).toNat) d.val
      Period.Valid F₀ p₀ ∧ Period.Close p₀ (sys.phasePeriod (fs x) (ks x) s)
        (J₀ * c.trialWeight a R α V K s)) :
    StepClose a R α V c.short c.long updated K M (Tprop n)
      (sys.external a R β γ w (fs x) (ks x))
      (Damping.Clusters.Transfer.price a F₀ G ((1+F₀)*I₀) ((1+F₀)*J₀) K) := by
  have hz (j : ℕ) : c.center j = middle c.short c.long updated j := by
    rw [Clock.center,hc]
    rfl
  have hn : c.N = middle c.short c.long updated (M+1) := hz _
  have hw' : c.trialWeight a R α V K =
      weight a R α V c.short c.long (outgoing c.short c.long updated) K M := by
    rw [Restore.Clock.trialWeight,hc]
  rw [Restore.Clock.PacketSystem.external,hn,hc]
  apply Damping.Clusters.Transfer.step_close_of_periods hbox hG hShear hF
  · intro s hu
    rw [← hn] at hu
    exact trial.phaseValid x hu hh (ht s hu)
  · intro j hj s hl hr
    have hlt : s < c.center M := (hr.trans_le
      ((middle_strict c.short c.long updated).monotone hj)).trans_eq (hz M).symm
    have hu : s < c.N := hlt.trans (c.strict (Nat.lt_succ_self M))
    refine ⟨Pold s,(hold s hlt).valid,?_,?_⟩
    · rw [← hw',mul_assoc (1+F₀)]
      exact trial.phaseClose x hu hh (hold s hlt)
    intro i
    rw [hz,hs.middles M le_rfl] at hlt
    rw [hs.middles j hj.le] at hl
    rw [hs.middles (j+1) hj] at hr
    rw [hs.old i s hlt,hU,Damping.Clusters.Transfer.table_eq hlt,
      Damping.Waits.nodeGen_of_edge c.short c.long (outgoing c.short c.long e) (m := j) hl hr]
  intro s hl hr
  rw [← hz] at hl
  rw [← hn] at hr
  obtain ⟨d,d',hd,rfl⟩ := signed_locate hl hr
  obtain ⟨hv,hclose⟩ := hnew d d' hd
  refine ⟨_,hv,?_,?_⟩
  · rw [← hw',mul_assoc (1+F₀)]
    exact hclose.mono (le_mul_of_one_le_left ((abs_nonneg _).trans hclose.1)
      (le_add_of_nonneg_right (zero_le_one.trans hF)))
  intro i
  obtain ⟨he,hj,ht'⟩ := hs.stamp hc d
  have ho := h.native hw (hm _ ht') M
  rw [he,transfers_after]
  simp only [fill,suffix,Nat.add_sub_cancel_left,hj]
  exact matrixStep_period ho _ _

end Kirchhoff.Weights.Phase
