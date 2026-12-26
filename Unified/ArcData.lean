module

public import Damping.ArcsBounds
public import Damping.ArcsPassiveMark
public import Damping.ArcsUnique

@[expose] public section

/-!
# Uniform finite-arc data

The quantity a is a common positive lower bound for the left
endpoints of the chosen event windows. The prescribed constant K
dominates the Lipschitz constants of the reference charts in the
two energy parameters. The finite support and frequencies are not
part of the choice of the radius or of the comparison constant.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc

open Damping.Arcs
open Set Filter

structure Uniform (β E H T m ν u a K C δ : ℝ) : Prop where
  energy : 0 ≤ E
  speed : 0 < m
  left : 0 < a
  mark : 1 ≤ K
  bound : Bounds β E m H T ν a C
  radius : Radius β E m H T u ν δ
  shift : β + δ ≤ H
  chart : markCost H T m ν ≤ C
  drag : passiveDrag (ceiling H) T ≤ C
  parameter : passiveShift (ceiling H) T ν * markedLip H m * K ≤ C

variable {β E E' H T m ν u a K C δ : ℝ}

/-- Choose the comparison constant and a uniform upper radius.
After choosing a smaller radius one imposes r ≤ δ on the data. -/
theorem uniform (T : ℝ) (hβ : β < H) (hE : 0 ≤ E) (hEH : E < H)
    (hm : 0 < m) (hν : 0 < ν) (hu : 0 < u) (ha : 0 < a) (hK : 1 ≤ K) :
    ∃ C ≥ 1, ∃ δ₀ > (0:ℝ), ∀ δ ∈ Ioc 0 δ₀, Uniform β E H T m ν u a K C δ := by
  obtain ⟨r,hr,ho⟩ := radius_exists β T hEH hm hu hν

  have hh : ∀ᶠ C in atTop, Bounds β E m H T ν a C ∧
      markCost H T m ν ≤ C ∧ passiveDrag (ceiling H) T ≤ C ∧
      passiveShift (ceiling H) T ν * markedLip H m * K ≤ C :=
    (bounds_large β E m H T ν a).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and (eventually_ge_atTop _)))
  obtain ⟨C,hb,hc,hd,hp⟩ := hh.exists
  refine ⟨C,hb.one,min r (H-β), lt_min hr (sub_pos.mpr hβ), ?_⟩
  intro δ hδ
  obtain ⟨hu,hv⟩ := le_min_iff.mp hδ.2
  exact ⟨hE,hm,ha,hK,hb,ho _ ⟨hδ.1,hu⟩,by linarith only [hv],hc,hd,hp⟩

variable {ι : Type*} [DecidableEq ι]

structure Input (B A : Finset ι) (β E E' H T m ν u a δ r σ τ κ : ℝ)
    (W L ρ d η : ι → ℝ) (P Q f g : ι → ℝ → ℝ)
    (i l : A) (z b : Modal.Mark.Chart ↥A) : Prop where
  band : Band B A β H T r W L ρ d η
  near : Near B A W P Q E E' r δ i z b
  ref : Reference A β H T E σ m τ u κ ν η f g i l b
  sign : |σ| = 1
  lower : a ≤ τ-u

variable {B A : Finset ι} {r σ τ κ t s S : ℝ} {W L ρ d η : ι → ℝ}
  {P Q f g x v y w Y U : ι → ℝ → ℝ} {i l : A} {z b : Modal.Mark.Chart ↥A}


theorem Input.slice (p : Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l z b)
    (h : Uniform β E H T m ν u a K C δ) :
    Slice B W β H T r E E' σ m (inputError B W P Q r E E') P Q :=
  p.near.slice p.band p.sign h.energy h.speed h.radius

theorem Input.margin (p : Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l z b)
    (h : Uniform β E H T m ν u a K C δ) : m^2 ≤ Modal.Mark.margin β E 0 0 i z :=
  p.ref.near p.band (p.slice h) (p.near.room p.band h.radius)
    (fun j hj => (p.near.active j hj).trans (by linarith [h.radius.pos]))

structure Step (B A : Finset ι) (β E E' H T r σ τ u κ ν C : ℝ)
    (W ρ d η : ι → ℝ) (P Q x v y w Y U : ι → ℝ → ℝ)
    (i l : A) (z : Modal.Mark.Chart ↥A) (t s S : ℝ) : Prop where
  stopped : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l z t s
  energy : Damping.Arcs.energy (B ∪ A) β x v 0 = E'
  ideal : Damping.Arcs.energy A β y w 0 = E
  support : ∀ j ∉ B ∪ A, x j = 0 ∧ v j = 0
  single : Single (B ∪ A) B β T r C ρ d x v t
  frozen : FrozenAt B A β H T r W ρ d η x v Y U l.val τ u κ ν t S
  initial : sample A Y U 0 = start i σ (stiffness B β x 0)
    (activeEnergy (B ∪ A) B β x v 0) z

  output : ‖sample A x v t - sample A Y U S‖ ≤ C * r
  external : ∀ j ∈ A, ∀ k : ℝ, d j = ρ j * k →
    ‖Oop k (curve (B ∪ A) β T x) (ρ j) t -
      Oop 0 (curve A (stiffness B β x 0) T Y) (η j) S‖ ≤ C * r

theorem Uniform.step_of_stopped (h : Uniform β E H T m ν u a K C δ)
    (p : Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l z b)
    (q : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l z t s)
    (hz : ∀ j ∉ B ∪ A, x j = 0 ∧ v j = 0) :
    ∃ Y U S, Step B A β E E' H T r σ τ u κ ν C W ρ d η P Q x v y w Y U i l z t s S := by
  have hx := (p.slice h).energy_eq p.band (p.margin h) q.fixed q.lift
  have hy : Damping.Arcs.energy A β y w 0 = E := by
    rw [← sample_energy, q.model]
    exact start_energy p.sign ((sq_nonneg m).trans (p.margin h))
  obtain ⟨Y,U,S,hf⟩ := p.near.frozen p.band p.sign h.energy h.speed h.radius p.ref q h.shift
  have ht := q.actual.time
  have hH := q.actual.control.pos.le
  have hν := q.hit.margin
  have hr := q.actual.scale
  have h₁ := stoppedError_nonneg hH ht hν
  have h₂ := externalLip_nonneg hH ht hν
  have hF := zero_le_one.trans (freezeFactor_ge H ht)
  refine ⟨Y,U,S,q,hx,hy,hz,h.bound.single h.left p.lower p.band q,
    hf,hf.model q.toStartAt hx,?_,?_⟩
  · exact hf.output.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₂) hF).trans h.bound.frozen) hr)
  · intro j hj k hk
    exact (hf.external hj hk).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h₁) hF).trans h.bound.frozen) hr)


theorem Uniform.step (h : Uniform β E H T m ν u a K C δ)
    (p : Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l z b) :
    ∃ x v y w Y U t s S,
      Step B A β E E' H T r σ τ u κ ν C W ρ d η P Q x v y w Y U i l z t s S := by
  obtain ⟨x,v,y,w,t,s,q,_,_,hz,_⟩ :=
    p.near.stop p.band p.sign h.energy h.speed h.radius p.ref
  obtain ⟨Y,U,S,hq⟩ := h.step_of_stopped p q hz
  exact ⟨x,v,y,w,Y,U,t,s,S,hq⟩

theorem Uniform.passive_mark (h : Uniform β E H T m ν u a K C δ)
    (p : Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l z b)
    (q : Step B A β E E' H T r σ τ u κ ν C W ρ d η P Q x v y w Y U i l z t s S)
    {M N : ι → ℝ → ℝ} {z₀ : Modal.Mark.Chart ↥A} {D k S₀ : ℝ}
    (h₀ : sample A M N 0 = start i σ (stiffness B β x 0)
      (activeEnergy (B ∪ A) B β x v 0) z₀)
    (hB : Bounded A (stiffness B β x 0) H T 0 0 η 0 M N)
    (hE : Damping.Arcs.energy A (stiffness B β x 0) M N 0 = activeEnergy (B ∪ A) B β x v 0)
    (hS : Hit T τ u κ ν (η l.val) (M l.val) (N l.val) S₀)
    (hD : 0 ≤ D) (hd : ∀ j, j ≠ i → ‖z j - z₀ j‖ ≤ D)
    (hk : |k| ≤ 1) (hk₂ : 2*k^2 ≤ β) (R : ℝ) :
    ‖Rop k (curve (B ∪ A) β T x) R t - Rop 0 (curve A (stiffness B β x 0) T M) R S₀‖ ≤
      C * |R| * (D+r) + C * |R*k| := by
  have hh := q.frozen.passive_mark q.stopped.toStartAt p.band (p.slice h) (p.margin h)
    h₀ hB hE hS hD hd hk hk₂ R
  exact hh.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.chart (abs_nonneg R))
      (add_nonneg hD p.band.window.scale))
    (mul_le_mul_of_nonneg_right h.drag (abs_nonneg _)))


/-- Comparison along the marked ideal family, in the same uniform
constant. This only uses the reference chart Lipschitz bound. -/
theorem Uniform.marked (h : Uniform β E H T m ν u a K C δ)
    {b b' : ℝ} (hx : Bounded A b H T 0 0 η 0 x v)
    (hy : Bounded A b' H T 0 0 η 0 y w)
    (hn : A.card ≤ 3) (hi : x i.val 0 = 0) (hi' : y i.val 0 = 0)
    (hv : m ≤ |v i.val 0 + w i.val 0|)
    (hd : ∀ j ∈ A.erase i.val, deviation x v y w j ≤
      K * ‖(b,Damping.Arcs.energy A b x v 0) - (b',Damping.Arcs.energy A b' y w 0)‖)
    (ht : Hit T τ u κ ν (η l.val) (x l.val) (v l.val) t)
    (hs : Hit T τ u κ ν (η l.val) (y l.val) (w l.val) s)
    (R : ℝ) :
    ‖Rop 0 (curve A b T x) R t - Rop 0 (curve A b' T y) R s‖ ≤
      C * |R| * ‖(b,Damping.Arcs.energy A b x v 0) - (b',Damping.Arcs.energy A b' y w 0)‖ :=
  (marked_transfer hx hy hn i.property l.property hi hi' h.speed hv h.mark hd ht hs R).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.parameter (abs_nonneg _))
      (norm_nonneg _))

end Kirchhoff.Unified.Arc
