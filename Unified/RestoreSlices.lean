module

public import Unified.RestoreGates
public import Unified.ArcObserved
public import Unified.ArcData

@[expose] public section

/-!
# Additional active inputs on the same physical slice

An auxiliary active input need not satisfy the matching conditions.
The passive data and total energy are those of the original trial.
The weighted comparison can thus use both actual stops at precisely
the same passive state, including the switch where the axes change.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Damping.Arcs
open Cascade.Directions (Pair)
open Damping.Waits (err)
open Damping.Sparse (FrequencyBox)
open Damping.Transfer.Modal (relative)

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)

theorem slots (α : ℝ) (e : Fin M) {i j : c.Time e} (hj : j.val = i.val+1) :
    Arc.Slots (c.inputAxis e i) (c.retainActive e i) (c.retainActive e j)
      (ActiveSlots.pad (c.retainActive e i))
      (Cascade.UniformInverse.Profile.weight α (Wiring.external I (c.m.kind e)) i.val) :=
  ⟨c.retain_ne_input e i,fun _ h => c.retain_same e hj h,
    ActiveSlots.pad_apply _,fun x y l _ => c.pad_gap e i x y l⟩

theorem read_output (r : Run) (e : Fin M) {i j : c.Time e} (hj : j.val = i.val+1) :
    c.activeOut r e i = Arc.readSlots (c.retainActive e j)
      (sample (activeAt e.val) (r.x (c.stamp e i)) (r.v (c.stamp e i)) (r.D (c.stamp e i))) := by
  funext k
  exact c.active_out_eq r e hj k

abbrev TrialInput (a R β E b C T u m d ψ : ℝ) (ω δ : Label → ℝ)
    (η : ℕ → Label → ℝ) (U ε τ : ℕ → ℝ) (z : c.Path)
    (e : Fin M) (i j : c.Time e) (x₀ x : c.Axis e → Pair) (f g : Label → ℝ → ℝ) :=
  let s := c.stamp e i
  Arc.Input (passive M e.val) (activeAt e.val) β E (c.energyAt z s) C T b m u d ψ
    (err U R a (e.val/4)) (ε s) (τ s) (ε (s+1))
    (arcWeight a R e.val) (arcCost a R e.val)
    (fun l => ω l / c.unit a R s) (c.drag a R δ s) (η e.val)
    (c.posAt β ε z s) (c.velAt β ε z s) f g
    (c.inputAxis e i) (c.inputAxis e j)
    (ActiveSlots.pad (c.retainActive e i) x) (ActiveSlots.pad (c.retainActive e i) x₀)

abbrev TrialStep (a R β E C T u m H : ℝ) (ω δ : Label → ℝ)
    (η : ℕ → Label → ℝ) (U ε τ : ℕ → ℝ) (z : c.Path)
    (e : Fin M) (i j : c.Time e) (q : c.Axis e → Pair)
    (x v y w X V : Label → ℝ → ℝ) (D S s' : ℝ) :=
  let s := c.stamp e i
  Arc.Step (passive M e.val) (activeAt e.val) β E (c.energyAt z s) C T
    (err U R a (e.val/4)) (ε s) (τ s) u (ε (s+1)) m H
    (arcWeight a R e.val) (fun l => ω l / c.unit a R s) (c.drag a R δ s) (η e.val)
    (c.posAt β ε z s) (c.velAt β ε z s) x v y w X V
    (c.inputAxis e i) (c.inputAxis e j) (ActiveSlots.pad (c.retainActive e i) q) D S s'

variable {c} {a R β E b C T u m d ψ A L α K H : ℝ} {ω δ : Label → ℝ} {γ : ℝ → ℝ}
    {η : ℕ → Label → ℝ} {U ε τ : ℕ → ℝ} {z : c.Path} {Y₀ : c.State}
    {e : Fin M} {i j : c.Time e} {f g : Label → ℝ → ℝ}

/-- The same comparison arc works for every admissible passive state
and every active input in the prescribed chart neighborhood. -/
theorem Nominal.inputs
    (h : c.Nominal β E b C η ε (fun _ => T) τ (fun _ => u) (fun _ => m) Y₀)
    (hf : FrequencyBox a R β A L C ω γ U c.short c.long)
    (ha : ∀ n l, l ∈ activeAt n → |relative a R (n/4) ω l - η n l| ≤ err U R a (n/4))
    (hε : ∀ s < c.N, |ε s| = 1) (hd : ∀ s < c.N, d ≤ τ s - u)
    (hψ : total a R U c.long ≤ ψ) (h₄ : Fourth a R α ψ c.short)
    (hj : j.val = i.val+1) :
    ∃ f g, ∀ z : c.Path, c.Matches z → c.Small α z → |c.energyAt z (c.stamp e i)-E| ≤ ψ →
      ∀ q : c.Axis e → Pair, ‖q-Y₀ e i‖ ≤ ψ →
        c.TrialInput a R β E b C T u m d ψ ω (dragOf β ω γ) η U ε τ z e i j (Y₀ e i) q f g := by
  obtain ⟨f,g,href⟩ := h e i j hj
  have hlt := c.source_lt e hj
  refine ⟨f,g,?_⟩
  intro z hz hs he q hq
  refine ⟨?_,⟨((hf.boxes M e.val).schedule.err_le _).trans hψ,he,
    h₄.input (c.passive_small β ε hz hs e i),?_⟩,href,hε _ hlt,hd _ hlt⟩
  · unfold drag
    rw [c.unit_edge a R e hj]
    exact physical_band hf e.isLt href.ideal (ha _)
  · exact fun l _ => (c.pad_gap e i _ _ l).trans hq

variable {ι : Type*} {Z : ι → c.Path} {Y : ι → Run}

/-- Select the actual trial run as the first member of the stepped triple.
Only the ideal and frozen companions have to be chosen. -/
theorem Paired.step
    (h : c.Paired a R β C E ω δ η U ε (fun _ => T) τ (fun _ => u) (fun _ => m) Z Y)
    (hu : Arc.Uniform β E C T b m u d K H ψ) (t : ι) (hz : c.Matches (Z t))
    (hj : j.val = i.val+1) {x₀ : c.Axis e → Pair}
    (hp : c.TrialInput a R β E b C T u m d ψ ω δ η U ε τ (Z t) e i j x₀ ((Z t).1 e i) f g) :
    ∃ y w X V S S', c.TrialStep a R β E C T u m H ω δ η U ε τ (Z t) e i j ((Z t).1 e i)
      ((Y t).x (c.stamp e i)) ((Y t).v (c.stamp e i)) y w X V ((Y t).D (c.stamp e i)) S S' := by
  obtain ⟨_,y,w,S,hq,_,_,hoff⟩ := h.local_stop t e i j hj
  unfold stoppedInput at hq
  dsimp only at hq
  rw [c.activeChart_eq hz] at hq
  have hoff' : ∀ l ∉ passive M e.val ∪ activeAt e.val,
      (Y t).x (c.stamp e i) l = 0 ∧ (Y t).v (c.stamp e i) l = 0 := by
    rw [passive_union]
    exact hoff
  obtain ⟨X,V,S',hs⟩ := hu.step_of_stopped hp hq hoff'
  exact ⟨y,w,X,V,S,S',hs⟩

end Kirchhoff.Unified.Stage.Restore.Clock
