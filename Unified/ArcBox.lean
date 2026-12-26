module

public import Unified.ArcTheorem
public import Damping.ArcsGate

@[expose] public section

/-!
# The finite arc estimates on a parameter box

An independently continued ideal family supplies its own durations,
section charts and solutions. In the smaller ball chosen below their
specified zeros all lie in the chosen window, and transversality at
the individual marks gives the uniform speed bound on this window.
This identifies the passive ideal operators with the actual prescribed
family at every point of the box.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc

open Damping.Arcs Set Filter
open scoped Topology

def Admissible (H : ℝ) (q : ℝ × ℝ) :=
  0 < q.1 ∧ q.1 ≤ H ∧ q.2 ≤ H ∧ 1 ≤ H * q.1

structure Box (β E H T m V t₀ t₁ K d₀ u C ϵ δ : ℝ) : Prop where
  choose : Selection β E H T m V t₀ t₁ K d₀ u C ϵ δ
  fit : K*d₀ ≤ u
  admissible : ∀ q ∈ Metric.ball (β,E) d₀, Admissible H q

variable {β E E' H T m V t₀ t₁ K d₀ u C ϵ δ : ℝ}

theorem admissible_near (hβ : 0 < β) (hβH : β < H) (hEH : E < H)
    (hi : 1 < H * β) :
    ∀ᶠ q in 𝓝 (β,E), Admissible H q := by
  have hx : ContinuousAt (fun q : ℝ × ℝ => q.1) (β,E) := continuousAt_fst
  have hv : ContinuousAt (fun q : ℝ × ℝ => q.2) (β,E) := continuousAt_snd
  have h₁ : ∀ᶠ q in 𝓝 (β,E), 0 < q.1 := hx.eventually (Ioi_mem_nhds hβ)
  have h₂ : ∀ᶠ q in 𝓝 (β,E), q.1 < H := hx.eventually (Iio_mem_nhds hβH)
  have h₃ : ∀ᶠ q in 𝓝 (β,E), q.2 < H := hv.eventually (Iio_mem_nhds hEH)
  have h₄ : ∀ᶠ q in 𝓝 (β,E), 1 < H*q.1 := (hx.const_mul H).eventually (Ioi_mem_nhds hi)
  filter_upwards [h₁,h₂,h₃,h₄] with q a b c d
  exact ⟨a,le_of_lt b,le_of_lt c,le_of_lt d⟩

theorem finite_box (hβ : 0 < β) (hβH : β < H) (hi : 1 < H * β)
    (hE : 0 ≤ E) (hEH : E < H)
    (hm : 0 < m) (hV : 0 < V) (ht : 0 < t₀) (hT : t₁ < T)
    (hK : 1 ≤ K) (hd : 0 < d₀) :
    ∃ u > (0:ℝ), ∃ b ∈ Ioc 0 d₀, ∃ C ≥ 1, ∃ ϵ > (0:ℝ),
      ∃ δ₀ > (0:ℝ), ∀ δ ∈ Ioc 0 δ₀, Box β E H T m V t₀ t₁ K b u C ϵ δ := by
  obtain ⟨u,hu⟩ := window_exists H ht hT hV
  obtain ⟨d,hd',hreg⟩ := Metric.eventually_nhds_iff.mp (admissible_near hβ hβH hEH hi)
  have hk := zero_lt_one.trans_le hK
  let b := min d₀ (min (u/K) d)
  have hb : 0 < b := lt_min hd (lt_min (div_pos hu.width hk) hd')
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (min_le_right d₀ (min (u/K) d))
  obtain ⟨C,hC,ϵ,hϵ,δ₀,h₀,h⟩ := reserve T hβ hβH hE hEH (half_pos hm)
    (by positivity : 0 < V/3) hu.width (half_pos ht) hK hb
  refine ⟨u,hu.width,b,⟨hb,min_le_left ..⟩,C,hC,ϵ,hϵ,δ₀,h₀,?_⟩
  intro δ hδ
  exact ⟨⟨hm,hV,ht,hEH.le,hu,h _ hδ⟩,(le_div_iff₀' hk).mp h₁,
    fun _ hq => hreg (lt_of_lt_of_le (Metric.mem_ball.mp hq) h₂)⟩

variable {ι : Type*} [DecidableEq ι]

/-- The duration estimate may be local at the nominal point. We only
need a two-parameter Lipschitz estimate for the marked chart. -/
structure Continued (A : Finset ι) (β E T m V t₀ t₁ K d₀ σ κ : ℝ) (η : ι → ℝ)
    (i l : A) (J : ℝ × ℝ → Modal.Mark.Chart ↥A) (D : ℝ × ℝ → ℝ)
    (F G : ℝ × ℝ → ι → ℝ → ℝ) : Prop where
  point : ∀ q ∈ Metric.ball (β,E) d₀, ReferencePoint A q.1 q.2 T m V t₀ t₁ σ (D q) κ
    η (F q) (G q) i l (J q)
  chart : ∀ q ∈ Metric.ball (β,E) d₀, ∀ q' ∈ Metric.ball (β,E) d₀,
    ∀ j, j ≠ i → ‖J q j - J q' j‖ ≤ K * ‖q - q'‖
  duration : ∀ q ∈ Metric.ball (β,E) d₀, |D q - D (β,E)| ≤ K * ‖q-(β,E)‖

variable {B A : Finset ι} {r σ κ : ℝ} {W L ρ d η : ι → ℝ}
  {P Q : ι → ℝ → ℝ} {i l : A} {z : Modal.Mark.Chart ↥A}
  {J : ℝ × ℝ → Modal.Mark.Chart ↥A} {D : ℝ × ℝ → ℝ}
  {F G : ℝ × ℝ → ι → ℝ → ℝ}

theorem Box.center (h : Box β E H T m V t₀ t₁ K d₀ u C ϵ δ) (hβ : 0 < β) :
    (β,E) ∈ Metric.ball (β,E) d₀ := by
  have hδ := h.choose.reserve.here.radius.pos
  exact Metric.mem_ball_self ((by positivity : 0 < (β+3)*δ).trans h.choose.reserve.box)

theorem Box.mark (h : Box β E H T m V t₀ t₁ K d₀ u C ϵ δ)
    (p : Band B A β H T r W L ρ d η)
    (o : Continued A β E T m V t₀ t₁ K d₀ σ κ η i l J D F G)
    (q : ℝ × ℝ) (hq : q ∈ Metric.ball (β,E) d₀) :
    MarkedArc A H T σ (m/2) (D (β,E)) u κ (V/3) q η (F q) (G q) i l (J q) (D q) := by
  have g := o.point q hq
  obtain ⟨hb,hbh,he,hi⟩ := h.admissible q hq
  have hm := reference_margin h.choose.low g.sign g.initial g.low
  have hg : Damping.Arcs.energy A q.1 (F q) (G q) 0 = q.2 := by
    rw [← sample_energy,g.initial]
    exact start_energy g.sign ((by positivity : 0 ≤ 2*(m/2)^2).trans hm)
  have ha := ideal_bounded p.window.one p.window.time hb hbh hi p.ideal p.square
    g.solution (hg.trans_le he)
  have hh := h.choose.window.gate h.choose.lower h.choose.speed g.orientation
    (o.point _ (h.center p.window.beta)).time
  have hk := zero_lt_one.trans_le h.choose.reserve.here.mark
  have hd := (o.duration q hq).trans_lt ((mul_lt_mul_of_pos_left
    (show ‖q - (β,E)‖ < d₀ by rwa [Metric.mem_ball,dist_eq_norm] at hq) hk).trans_le h.fit)
  exact MarkedArc.of_shift ha p.card (half_pos h.choose.low) g.sign g.initial
    ((half_lt_self h.choose.low).le.trans g.low) hh hd g.zero
    (by linarith only [g.transverse]) h.choose.window.speed

theorem Box.passive (h : Box β E H T m V t₀ t₁ K d₀ u C ϵ δ)
    (p : Band B A β H T r W L ρ d η)
    (o : Continued A β E T m V t₀ t₁ K d₀ σ κ η i l J D F G)
    (q : ℝ × ℝ) (hq : q ∈ Metric.ball (β,E) d₀)
    (q' : ℝ × ℝ) (hq' : q' ∈ Metric.ball (β,E) d₀) (R : ℝ) :
    ‖Rop 0 (curve A q.1 T (F q)) R (D q) -
      Rop 0 (curve A q'.1 T (F q')) R (D q')‖ ≤ C * |R| * ‖q-q'‖ :=
  h.choose.reserve.here.mark_transfer (h.mark p o q hq) (h.mark p o q' hq') p.card
    (o.point _ hq).sign (o.chart _ hq _ hq') R

theorem Box.solve (h : Box β E H T m V t₀ t₁ K d₀ u C ϵ δ)
    (p : Band B A β H T r W L ρ d η)
    (o : Continued A β E T m V t₀ t₁ K d₀ σ κ η i l J D F G)
    (a : Near B A W P Q E E' r δ i z (J (β,E))) :
    let q := entryParameter B β E' P Q
    ∃ x v y w Y U t s S,
      Solution B A β E E' H T (m/2) (V/3) u C r σ (D (β,E)) κ d₀ W L ρ d η P Q
        x v y w Y U (F q) (G q) i l z (J q) t s S (D q) := by
  have hp := h.choose.input p a (o.point _ (h.center p.window.beta))
  have hu := h.choose.reserve.here
  obtain ⟨x,v,y,w,Y,U,t,s,S,hs⟩ := hu.step hp
  have hin := h.choose.reserve.inside hp
  have hm := h.mark p o _ hin
  refine ⟨x,v,y,w,Y,U,t,s,S,hs,hu.smooth hp hs.stopped,?_,hm,
    fun _ hD hd _ hk hk₂ => hu.passive hp hs hm hD hd hk hk₂⟩
  rw [hs.parameter]
  exact hin

end Kirchhoff.Unified.Arc
