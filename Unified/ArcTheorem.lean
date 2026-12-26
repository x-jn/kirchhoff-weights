module

public import Unified.ArcLemma
public import Unified.ArcMoving
public import Damping.ArcsWindow
public import Damping.ArcsOutputs

@[expose] public section

/-!
# Uniform finite arcs from a transverse reference

The numerical choices in finite_arcs precede every choice of labels,
passive support, energy perturbation and actual trajectory. The reference
hypotheses are those of an undamped arc with a signed initial low root,
a prescribed crossing, and lower bounds on the initial speed and final
transverse derivative. The reference chart is needed for the moving
mark, but its marked hitting time is constructed here.

Use Selection.input for the section, Selection.solve for one arc,
Uniform.compare_union for two states, and Uniform.mark_transfer
for the estimate between two marked parameters.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc

open Damping.Arcs
open Set

structure Selection (β E H T m V t₀ t₁ K d₀ u C ϵ δ : ℝ) : Prop where
  low : 0 < m
  speed : 0 < V
  lower : 0 < t₀
  bound : E ≤ H
  window : WindowChoice H T t₀ t₁ V u
  reserve : Reserve β E H T (m/2) (V/3) u (t₀/2) K C δ ϵ d₀

variable {β E E' H T m V t₀ t₁ K d₀ u C ϵ δ : ℝ}

theorem finite_arcs (hβ : 0 < β) (hβH : β < H) (hE : 0 ≤ E) (hEH : E < H)
    (hm : 0 < m) (hV : 0 < V) (ht : 0 < t₀) (hT : t₁ < T)
    (hK : 1 ≤ K) (hd : 0 < d₀) :
    ∃ u > (0:ℝ), ∃ C ≥ 1, ∃ ϵ > (0:ℝ), ∃ δ₀ > (0:ℝ), ∀ δ ∈ Ioc 0 δ₀,
      Selection β E H T m V t₀ t₁ K d₀ u C ϵ δ := by
  obtain ⟨u,hu⟩ := window_exists H ht hT hV
  obtain ⟨C,hC,ϵ,hϵ,δ₀,h₀,h⟩ := reserve T hβ hβH hE hEH (half_pos hm)
    (by positivity : 0 < V/3) hu.width (half_pos ht) hK hd
  exact ⟨u,hu.width,C,hC,ϵ,hϵ,δ₀,h₀,fun _ hδ => ⟨hm,hV,ht,hEH.le,hu,h _ hδ⟩⟩

variable {ι : Type*} [DecidableEq ι]

structure ReferencePoint (A : Finset ι) (β E T m V t₀ t₁ σ τ κ : ℝ)
    (η : ι → ℝ) (f g : ι → ℝ → ℝ)
    (i l : A) (b : Modal.Mark.Chart ↥A) : Prop where
  solution : IsArc A β η 0 f g (Icc 0 T)
  initial : sample A f g 0 = start i σ β E b
  sign : |σ| = 1
  low : m ≤ |g i.val 0|
  time : τ ∈ Icc t₀ t₁
  zero : f l.val τ = 0
  orientation : |κ| = 1
  transverse : V ≤ κ * (η l.val * g l.val τ)

variable {B A : Finset ι} {r σ τ κ t s S a ν : ℝ}
  {W L ρ d η : ι → ℝ} {P Q f g x v y w Y U : ι → ℝ → ℝ}
  {i l : A} {z b : Modal.Mark.Chart ↥A}

theorem Selection.input (h : Selection β E H T m V t₀ t₁ K d₀ u C ϵ δ)
    (p : Band B A β H T r W L ρ d η)
    (q : Near B A W P Q E E' r δ i z b)
    (o : ReferencePoint A β E T m V t₀ t₁ σ τ κ η f g i l b) :
    Input B A β E E' H T (m/2) (V/3) u (t₀/2) δ r σ τ κ W L ρ d η P Q f g i l z b := by
  have hf := p.reference_bound h.bound h.low o.sign o.solution o.initial o.low
  exact ⟨p,q,h.window.reference h.lower h.speed h.low o.sign o.orientation
    hf o.initial o.low o.time o.zero o.transverse, o.sign, h.window.lower o.time.1⟩

/-- A differentiable germ through the specified stopped solution.
Agreement is asserted on the entire common time interval, allowing
any implementation of the extension off that interval. -/
def SmoothAtStep (B A : Finset ι) (β E E' H T m ν u C r σ τ κ : ℝ)
    (W L ρ d η : ι → ℝ) (P Q x v y w : ι → ℝ → ℝ)
    (i l : A) (z : Modal.Mark.Chart ↥A) (t s : ℝ) : Prop :=
  ∃ X V Y U D S,
    Family B A β H T r E E' σ m (inputError B W P Q r E E') τ u κ ν W L ρ d η P Q
      i l id z X V Y U D S ∧
    Differentiated B A β T C (inputError B W P Q r E E') ρ d η X V Y U D S z ∧
    t = D z ∧ s = S z ∧ Agree (B ∪ A) T x v (X z) (V z) ∧ Agree A T y w (Y z) (U z)

theorem Uniform.smooth (h : Uniform β E H T m ν u a K C δ)
    (p : Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l z b)
    (q : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l z t s) :
    SmoothAtStep B A β E E' H T m ν u C r σ τ κ W L ρ d η P Q x v y w i l z t s := by
  obtain ⟨X,V,Y,U,D,S,ha,hb⟩ := h.derivative p
  exact ⟨X,V,Y,U,D,S,ha,hb,q.unique ha.nearby.self_of_nhds.2⟩

/-- One physical stopped solution together with both comparison
solutions, a smooth local chart through it, and the ideal arc at
the moving mark. The passive estimate is valid also at labels
outside the finite support. -/
structure Solution (B A : Finset ι) (β E E' H T m ν u C r σ τ κ d₀ : ℝ)
    (W L ρ d η : ι → ℝ) (P Q x v y w Y U M N : ι → ℝ → ℝ)
    (i l : A) (z z₀ : Modal.Mark.Chart ↥A) (t s S S₀ : ℝ) : Prop where
  step : Step B A β E E' H T r σ τ u κ ν C W ρ d η P Q x v y w Y U i l z t s S
  smooth : SmoothAtStep B A β E E' H T m ν u C r σ τ κ W L ρ d η P Q x v y w i l z t s
  entry : parameter (B ∪ A) B β x v 0 ∈ Metric.ball (β,E) d₀
  mark : MarkedArc A H T σ m τ u κ ν (entryParameter B β E' P Q) η M N i l z₀ S₀
  passive : ∀ D : ℝ, 0 ≤ D → (∀ j, j ≠ i → ‖z j - z₀ j‖ ≤ D) →
    ∀ k : ℝ, |k| ≤ 1 → 2*k^2 ≤ β → ∀ R : ℝ,
    ‖Rop k (curve (B ∪ A) β T x) R t -
      Rop 0 (curve A (entryParameter B β E' P Q).1 T M) R S₀‖ ≤
      C * |R| * (D+r) + C * |R*k|

theorem Reserve.extend (h : Reserve β E H T m ν u a K C δ ϵ d₀)
    (p : Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l z b)
    (q : Step B A β E E' H T r σ τ u κ ν C W ρ d η P Q x v y w Y U i l z t s S)
    {z₀ : Modal.Mark.Chart ↥A}
    (hz : ∀ j, j ≠ i → ‖z₀ j - b j‖ ≤ K * ‖entryParameter B β E' P Q - (β,E)‖) :
    ∃ M N S₀, Solution B A β E E' H T m ν u C r σ τ κ d₀ W L ρ d η P Q
      x v y w Y U M N i l z z₀ t s S S₀ := by
  obtain ⟨M,N,S₀,hm⟩ := h.move p hz
  refine ⟨M,N,S₀,q,h.here.smooth p q.stopped,?_,hm,
    fun _ hD hd _ hk hk₂ => h.here.passive p q hm hD hd hk hk₂⟩
  rw [q.parameter]
  exact h.inside p

theorem Selection.solve (h : Selection β E H T m V t₀ t₁ K d₀ u C ϵ δ)
    (p : Band B A β H T r W L ρ d η)
    (q : Near B A W P Q E E' r δ i z b)
    (o : ReferencePoint A β E T m V t₀ t₁ σ τ κ η f g i l b)
    (J : ℝ × ℝ → Modal.Mark.Chart ↥A)
    (hJ : ∀ q ∈ Metric.ball (β,E) d₀, ∀ j, j ≠ i → ‖J q j - b j‖ ≤ K * ‖q-(β,E)‖) :
    ∃ x v y w Y U M N t s S S₀, Solution B A β E E' H T (m/2) (V/3) u C r σ τ κ d₀
      W L ρ d η P Q x v y w Y U M N i l z (J (entryParameter B β E' P Q)) t s S S₀ := by
  have hi := h.input p q o
  obtain ⟨x,v,y,w,Y,U,t,s,S,hq⟩ := h.reserve.here.step hi
  obtain ⟨M,N,S₀,hs⟩ := h.reserve.extend hi hq (hJ _ (h.reserve.inside hi))
  exact ⟨x,v,y,w,Y,U,M,N,t,s,S,S₀,hs⟩

end Kirchhoff.Unified.Arc
