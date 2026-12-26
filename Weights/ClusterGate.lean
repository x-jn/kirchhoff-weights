module

public import Weights.ClusterMotion
public import Damping.ArcsEvent

@[expose] public section

/-!
# Stopping a packet on a prescribed central section

The gate is fixed before the trial varies. The time is obtained from
the marked scalar trajectory. Continuity follows by comparing two
times at the fixed second time, using only continuity of the
unstopped position at that time.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open MeasureTheory Set Filter
open Damping.Arcs (Damped Gate Hit)

variable {X : Type*} [TopologicalSpace X]

theorem continuousOn_of_hit {s : Set X} {T τ w θ m η d : ℝ}
    {x v b : X → ℝ → ℝ} {D : X → ℝ}
    (u : ∀ t ∈ s, Hit T τ w θ m η (x t) (v t) (D t))
    (h : ∀ t, Damped T η d (b t) (x t) (v t))
    (hx : ∀ a ∈ Icc 0 T, Continuous fun t => x t a) :
    ContinuousOn D s := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt]
  intro t
  have hf : Continuous (fun y : s => |x y.val (D t.val)-x t.val (D t.val)| / m) :=
    (((hx _ (u t.val t.property).mem).comp continuous_subtypeVal).sub
      continuous_const).abs.div_const _
  have hu := hf.tendsto t
  simp only [sub_self,abs_zero,zero_div] at hu
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) hu
  · rw [Real.dist_eq]
    exact (u y.val y.property).difference (u t.val t.property) (h y.val) le_rfl

end Kirchhoff.Weights.Cluster

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Weights.Cluster
open Damping.Arcs (Damped Gate Hit)

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
  {D : support M → Param} {r : support M → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  (a : c.PacketSystem D r ν)
  {X : Type*} [TopologicalSpace X] {z : X → c.Path}

def input (y : c.Path) (i : ℕ) (g : Packets D r) : Packets D r :=
  sectionInput ν (c.marked a.start i) (a.θ i) a.β (c.energyAt y i)
    (fun j => c.read i j.val y) g

def curve (y : c.Path) (i : ℕ) (g : Packets D r) : ℝ → Packets D r :=
  flow a.elastic (a.damping i) a.time (a.input y i g)

def marker (y : c.Path) (i : ℕ) (g : Packets D r) (t : ℝ) : Pair :=
  central (a.curve y i g t) (c.marked a.start (i+1))

def speed (i : ℕ) := (D (c.marked a.start (i+1))).1 * a.ρ i

theorem curve_solves (y : c.Path) (i : ℕ) (g : Packets D r) :
    OnArc ν a.β (phase D r (a.ρ i)) (a.curve y i g) (Icc 0 a.T) :=
  flow_solves _ _ _ _

theorem curve_initial (y : c.Path) (i : ℕ) (g : Packets D r) :
    a.curve y i g 0 = a.input y i g :=
  flow_zero _ _ _ _

theorem marker_damped (y : c.Path) (i : ℕ) (g : Packets D r) :
    Damped a.T (a.speed i) ((D (c.marked a.start (i+1))).2 * a.ρ i / 2)
      (rigidity ν a.β (a.curve y i g))
      (fun u => (a.marker y i g u).1) (fun u => (a.marker y i g u).2) := by
  intro u hu
  rw [Damping.Transfer.DampedAt,show 2 * ((D (c.marked a.start (i+1))).2 *
    a.ρ i / 2) = (D (c.marked a.start (i+1))).2 * a.ρ i by ring]
  exact (a.curve_solves y i g).central_deriv hu _

theorem input_continuous (hz : Continuous z) (i : ℕ) :
    Continuous (fun t : X × Packets D r => a.input (z t.1) i t.2) := by
  exact continuous_sectionInput ν _ _ _ ((c.continuous_energyAt i).comp
    (hz.comp continuous_fst)) (continuous_pi fun j => (c.read i j.val).continuous.comp
    (hz.comp continuous_fst)) continuous_snd

theorem marker_continuous (hz : Continuous z) (i : ℕ) {u : ℝ} (hu : u ∈ Icc 0 a.T) :
    Continuous (fun t : X × Packets D r => (a.marker (z t.1) i t.2 u).1) := by
  have hc := flow_continuous a.elastic (a.damping i) a.time (a.input_continuous hz i)
    (continuous_const (y := u)) (fun _ => hu)
  exact (((continuous_apply (c.marked a.start (i+1))).comp hc).eval continuous_const).fst

def Gates (z : X → c.Path) (τ w m : ℕ → ℝ) : Prop :=
  ∀ i < c.N, Gate a.T (τ i) (w i) (a.θ (i+1)) (m i) ∧
    ∀ t g, g ∈ Candidate.Tube D r →
      |(a.marker (z t) i g (τ i)).1| < m i * w i ∧
      ∀ u ∈ Icc (τ i-w i) (τ i+w i),
        m i ≤ a.θ (i+1) * (a.speed i * (a.marker (z t) i g u).2)

def Stops (z : X → c.Path) (τ w m : ℕ → ℝ) (κ : X → ℕ → Packets D r → ℝ) : Prop :=
  (∀ i < c.N, ∀ t g, g ∈ Candidate.Tube D r →
    Hit a.T (τ i) (w i) (a.θ (i+1)) (m i) (a.speed i)
      (fun u => (a.marker (z t) i g u).1) (fun u => (a.marker (z t) i g u).2) (κ t i g)) ∧
  (∀ i, c.N ≤ i → ∀ t g, κ t i g = 0) ∧
  (∀ i < c.N, ∀ t g, 0 < clip a.T (κ t i g))

variable {a} {τ w m : ℕ → ℝ} {κ : X → ℕ → Packets D r → ℝ}

omit [TopologicalSpace X] in
theorem Gates.stops (h : a.Gates z τ w m) : ∃ κ, a.Stops z τ w m κ := by
  classical
  have hh (i : ℕ) (hi : i < c.N) (t : X) (g : Packets D r)
      (hg : g ∈ Candidate.Tube D r) := (h i hi).1.cross (a.marker_damped (z t) i g)
    le_rfl ((h i hi).2 t g hg).1 ((h i hi).2 t g hg).2
  choose D₁ hD using hh
  let stop := fun t i g => if hi : i < c.N then
    if hg : g ∈ Candidate.Tube D r then D₁ i hi t g hg else τ i else 0
  refine ⟨stop,?_,?_,?_⟩
  · intro i hi t g hg
    simp only [stop,dite_eq_left hi,dite_eq_left hg]
    exact (hD i hi t g hg).1
  · intro i hi t g
    simp [stop,not_lt.mpr hi]
  intro i hi t g
  simp only [stop,dite_eq_left hi]
  by_cases hg : g ∈ Candidate.Tube D r
  · have hu := (hD i hi t g hg).1
    rw [dite_eq_left hg,clip_eq hu.mem]
    exact hu.duration.1
  have hu := (h i hi).1.inside (h i hi).1.center
  rw [dite_eq_right hg,clip_eq (Ioo_subset_Icc_self hu)]
  exact hu.1

theorem Stops.clock (h : a.Stops z τ w m κ) (hz : Continuous z) (i : ℕ) (hi : i < c.N) :
    ContinuousOn (fun t : X × Packets D r => κ t.1 i t.2)
      {t | t.2 ∈ Candidate.Tube D r} :=
  continuousOn_of_hit (X := X × Packets D r) (s := {t | t.2 ∈ Candidate.Tube D r})
    (T := a.T) (τ := τ i) (w := w i) (θ := a.θ (i+1)) (m := m i)
    (η := a.speed i) (d := (D (c.marked a.start (i+1))).2 * a.ρ i / 2)
    (b := fun t => rigidity ν a.β (a.curve (z t.1) i t.2))
    (D := fun t => κ t.1 i t.2)
    (x := fun t u => (a.marker (z t.1) i t.2 u).1)
    (v := fun t u => (a.marker (z t.1) i t.2 u).2)
    (fun t ht => h.1 i hi t.1 t.2 ht)
    (fun t => a.marker_damped (z t.1) i t.2)
    (fun _ hu => a.marker_continuous hz i hu)

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
