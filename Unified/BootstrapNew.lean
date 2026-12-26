module

public import Unified.BootstrapEntry
public import Unified.BootstrapPeriods
public import Unified.StageLossOverlap
public import Damping.SparseTransmission
public import Weights.PhaseDamped

@[expose] public section

/-!
# One retained label on the new edge

The model transfer is undamped. The actual transfer is the reduced
one at the physical frequency and physical damping. Both periods
are normalized using their own times in the source clock.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions
open Weights.Old (Period)
open Bootstrap (periodPrice moving_period)
open Damping.Arcs Damping.Transfer
open Gevrey.Averaging (Admissible)

variable {σ : Type} {p M K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R β α H b m sign J V F L C G S τ ν w₀ : ℝ} {U : ℕ → ℝ}
    {ω δ η W : Label → ℝ} {ε : ℕ → ℝ} {r : Run}
    {e : Fin (M+1)} {i : c.Time e} {y w : Label → ℝ → ℝ}

theorem ModelInput.period
    (h : c.ModelInput e i β b V J (c.trialWeight a R α U K (c.stamp e i)) m r y w)
    (he : e.val = M)
    (hm : 0 < m) (hJ : 0 ≤ J) (hV : 0 ≤ V) (hF : 0 ≤ F)
    (hy : y (c.omitted (c.stamp e i)) 0 = 0) :
    let s := c.stamp e i
    let A := activeAt e.val
    let B := passive (M+1) e.val
    let x := r.x s
    let v := r.v s
    let ρ := fun j => ω j / c.unit a R s
    let d := c.drag a R δ s
    let q := radius a R U c.short c.long c.out s
    let k := c.omitted (s+1)
    Bounded (support (M+1)) β H (r.T s) q W ρ d x v →
    Bounded A b H (r.T s) 0 0 η 0 y w →
    (∀ j ∈ B, |ρ j| ≤ H*q*W j) → (∀ j ∈ A, |ρ j| ≤ H) →
    (∀ j ∈ A, |ρ j-η j| ≤ F*q) → (∀ j ∈ A, d j ≤ F*q) →
    k ∈ A → Hit (r.T s) τ w₀ sign ν (ρ k) (x k) (v k) (r.D s) →
    Hit (r.T s) τ w₀ sign ν (η k) (y k) (w k) S →
    Period.Close (Period.ofPhysical (stiffness A b y) S)
      (physical (stiffness (support (M+1)) β x) (r.D s))
      (periodPrice H (r.T s) m ν J V F * c.trialWeight a R α U K s) := by
  intro s A B x v ρ d q k ha hb hρ hρ' hf hd hk hh hh'
  have hA : A ⊆ support (M+1) := active_subset e.isLt
  have hBA : Disjoint B A := Finset.sdiff_disjoint
  have hAB : B ∪ A = support (M+1) := by
    ext l
    change l ∈ (support (M+1) \ A) ∪ A ↔ _
    rw [Finset.mem_union,Finset.mem_sdiff]
    exact ⟨fun h => h.elim And.left (fun t => hA t),fun hl =>
      (em (l ∈ A)).elim Or.inr (fun hn => Or.inl ⟨hl,hn⟩)⟩
  have hc : A.card ≤ 3 := by
    rw [show A = activeAt e.val from rfl,active_card]
    split <;> decide
  have hs : c.center M ≤ s := (congrArg c.center he).symm.trans_le (c.stamp_mem e i).1
  have hr : q ≤ c.trialWeight a R α U K s :=
    Damping.Extension.radius_le_weight (r := radius a R U c.short c.long c.out)
      (α := α) hs (delta_pos α c.short K M).le
  have hp := h.param
  rw [← hAB] at hp ha ⊢
  exact moving_period ha hb hBA hc h.low h.position hy hm h.speed hr hJ hV h.chart hp
    hρ hρ' hF hf hd hk hh hh'

/-- The ideal period is shared by all retained labels of a shot. The
test label need not be in the physical support of the current stage. -/
theorem new_step {p₀ : Period} {s : ℕ} {l : Label} {γ : ℝ} {z : c.Path}
    (hl : c.Launched a R β ω δ ε z r) (ht : c.Stopped a R ω ε r)
    (hs : s < c.N) (hstart : c.center M ≤ s)
    (hδ : δ l = Real.sqrt β * γ) (htest : Passive.Test a R β γ (ω l) G l.1)
    (hv : Period.Valid L p₀)
    (hc : Control H (r.T s) (stiffness (support (M+1)) β (r.x s)))
    (hh : H ≤ L) (hd : Admissible L (r.D s))
    (hp : Period.Close p₀ (physical (stiffness (support (M+1)) β (r.x s)) (r.D s))
      (C * c.trialWeight a R α U K s)) :
    Weights.Phase.NewStep a R β γ (ω l) L G C (c.trialWeight a R α U K s) l.1 (M/4)
      (ofPairOp (p₀.U (ω l / Damping.Waits.freq R a (M/4))))
      (c.reduced a R β ω δ r l s) := by
  have hD := ht.duration hs
  refine ⟨htest,p₀,_,hv,physical_valid
    (Loss.shorten (hc.enlarge hh) ⟨hD.1.le,hD.2.le⟩) hd,hp,rfl,?_⟩
  have hunit : c.unit a R s = Damping.Waits.freq R a (M/4) := by
    rw [unit,Damping.Waits.nodeGen_of_edge c.short c.long c.out (m := M) hstart hs]
  rw [Damping.Sparse.reduced_at_stop hl ht _ hs,hδ,hunit]
  rfl

end Kirchhoff.Unified.Stage.Restore.Clock
