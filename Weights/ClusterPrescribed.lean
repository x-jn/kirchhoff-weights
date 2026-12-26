module

public import Weights.ClusterNominal
public import Weights.ClusterLaunch

@[expose] public section

/-!
# All gates of a signed trial box

The nominal arc and its prescribed window are selected at each
chronological step. The two readings of a shared middle use the same
input coordinates. No assumption on the generated history appears
in the choice of these gates.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open Set MeasureTheory Cascade Weights.Cluster
open Damping.Arcs (Radius Gate)
open Damping.Transfer.Modal (relative decay)
open Damping.Waits (cutoff err)

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
  {D : support M → Param} {r : support M → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  (g : c.PacketSystem D r ν) {H E b ψ a R α u m A L : ℝ}
  {W : ℕ → support M → ℝ} {d : Label → ℝ} {γ : ℝ → ℝ}
  {U τ : ℕ → ℝ} {η : ℕ → Label → ℝ} {Y₀ : c.State} {B : c.Box}

theorem prescribed
    (hw : ∀ t : B.box, (c.packetPath t.val (fun _ _ => 0)).Window
      (ν := ν) (β := g.β) (T := g.T) (ρ := g.ρ) (c.marked g.start) c.N H W)
    (hq : Clearance H g.T g.β b ψ m r (fun j => cutoff α c.short j.val.1))
    (hs : c.Nominal g.β E b H η g.θ (fun _ => g.T) τ (fun _ => u) (fun _ => m) Y₀)
    (hf : Damping.Sparse.FrequencyBox a R g.β A L H d γ U c.short c.long)
    (ha : ∀ n l, l ∈ activeAt n → |relative a R (n/4) d l - η n l| ≤ err U R a (n/4))
    (hρ : ∀ i < c.N, |g.ρ i| ≤ 1)
    (hphys : ∀ e (i j : c.Time e), j.val = i.val + 1 → ∀ l ∈ activeAt e.val,
      g.labelRate (c.stamp e i) l = relative a R (e.val/4) d l ∧
      g.labelDrag (c.stamp e i) l = decay a R g.β (e.val/4) d γ l)
    (hθ : ∀ i ≤ c.N, |g.θ i| = 1) (hE : 0 ≤ E) (hb : 0 < b) (hH : 2 ≤ H)
    (hr : Radius g.β E b H g.T u m ψ)
    (hψ : total a R U c.long ≤ ψ) (h₄ : Fourth a R α ψ c.short)
    (hanchor : B.Anchored)
    (hrad : ∀ v i, B.rad v i ≤ cutoff α c.short (c.slotLabel v).1)
    (htiny : ∀ j : support M, tolerance (r j) ≤ cutoff α c.short j.val.1)
    (he : ∀ t : B.box, ∀ i < c.N, |c.energyAt t.val i - E| ≤ ψ)
    (hx : ∀ t : B.box, ∀ e (i : c.Time e), ‖t.val.1 e i - Y₀ e i‖ ≤ ψ) :
    g.Gates (fun t : B.box => t.val) τ (fun _ => u) (fun _ => m) ∧
    (∀ t : B.box, ∀ i < c.N, b^2/2 ≤ c.margin g.β t.val i) ∧
    (∀ i < c.N, g.speed i * (3 * tolerance (r (c.marked g.start (i+1)))) ≤ m) := by
  have step (n : ℕ) (hi : n < c.N) :
      Gate g.T (τ n) u (g.θ (n+1)) m ∧
      g.speed n * (3 * tolerance (r (c.marked g.start (n+1)))) ≤ m ∧
      ∀ t : B.box, b^2/2 ≤ c.margin g.β t.val n ∧
      ∀ f ∈ Candidate.Tube D r, |(g.marker t.val n f (τ n)).1| < m*u ∧
        ∀ v ∈ Icc (τ n-u) (τ n+u),
          m ≤ g.θ (n+1) * (g.speed n * (g.marker t.val n f v).2) := by
    obtain ⟨e,i,j,rfl,hj⟩ := c.locate hi
    obtain ⟨x,v,href⟩ := hs e i j hj
    have hp := physical_band hf e.isLt href.ideal (ha _)
    have hband := hphys e i j hj
    refine ⟨href.gate,hq.velocity _ (by linarith only [hH]) ?_,?_⟩
    · have ht : (c.marked g.start (c.stamp e i+1)).val ∈ activeAt e.val := by
        rw [c.marked_val g.start hi,Nat.succ_eq_add_one,← c.stamp_succ e hj]
        exact (c.inputAxis e j).property
      rw [← g.labelRate_marked,(hband _ ht).1]
      exact (le_abs_self _).trans (hp.freq _ ht)
    intro t
    have hsmall : c.Small α t.val :=
      fun v k => (t.property.2.2.1.1 v k).trans (hrad v k)
    have hn := near_input h₄ (c.matches_box hanchor t) hsmall g.β g.θ e i (Y₀ e i)
      (((hf.boxes M e.val).schedule.err_le _).trans hψ) (he t _ hi) (hx t e i)
    constructor
    · have hv := hn.slice hp (hθ _ hi.le) hE hb hr
      have hm := href.near hp hv (hn.room hp hr)
        (fun l hl => (hn.active l hl).trans (by linarith only [hr.pos]))
      rw [c.margin_input g.β g.θ]
      exact hv.available hp hm
    intro f hf'
    have hu (l : support M) (hl : l.val ∉ activeAt e.val) :
        ‖c.read (c.stamp e i) l.val t.val‖ ≤ cutoff α c.short l.val.1 :=
      box_passive hanchor hrad t hi l.property
        (by rwa [wholeEdge_eq (c.stamp_mem e i).1 (c.stamp_lt hj)])
    have q := g.near_reference (hw t) hq hj (hθ _ hi.le) hE hb hH hr hp hn href
      (hρ _ hi) (fun l hl => (hband l hl).1) (fun l hl => (hband l hl).2) hu htiny hf'
    exact ⟨q.1,q.2.1⟩
  exact ⟨fun i hi => ⟨(step i hi).1,fun t => ((step i hi).2.2 t).2⟩,
    fun t i hi => ((step i hi).2.2 t).1,fun i hi => (step i hi).2.1⟩

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
