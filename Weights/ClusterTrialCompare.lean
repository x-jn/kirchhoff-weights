module

public import Weights.ClusterTrial

@[expose] public section

/-!
# Comparing the actual coefficients of two trials

The distance on the right uses the prescribed energy levels and the
retained coordinates. The missing velocity, the stopping error and
the number of passive labels do not enter the constant multiplying
the distance. The loss comparison allows unequal stopping times.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Weights.Cluster

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
  {D : support M → Param} {r : support M → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  (a : c.PacketSystem D r ν) {H B C δ d e t s : ℝ} {L : ℕ → support M → ℝ}
  {i : ℕ} {A : Finset (support M)}

def error (z : c.Path) (κ : ℕ → Packets D r → ℝ) (i : ℕ) : Packets D r :=
  (c.packetPath z κ).errors a.elastic a.damping a.time (c.marked a.start) a.θ i

def point (z : c.Path) (κ : ℕ → Packets D r → ℝ) (i : ℕ) : support M → Pair :=
  (c.packetPath z κ).state a.elastic a.damping a.time (c.marked a.start) a.θ i

def arc (z : c.Path) (κ : ℕ → Packets D r → ℝ) (i : ℕ) : ℝ → Packets D r :=
  (c.packetPath z κ).trajectory a.elastic a.damping a.time (c.marked a.start) a.θ i

def trialGap (A : Finset (support M)) (L : support M → ℝ) (d : ℝ)
    (z y : c.Path) (κ κ' : ℕ → Packets D r → ℝ) (i : ℕ) :=
  |c.energyAt z i - c.energyAt y i| + d +
    passiveGap A L (fun j => tolerance (r j))
      ((c.packetPath z κ).base i) ((c.packetPath y κ').base i)
      (a.error z κ i) (a.error y κ' i)

theorem trimmed (z : c.Path) (κ : ℕ → Packets D r → ℝ) (hi : i ≤ c.N) :
    replaceV (c.marked a.start i) (a.point z κ i) 0 = (c.packetPath z κ).base i := by
  have h0 : ((c.packetPath z κ).base i (c.marked a.start i)).2 = 0 := by
    simp [c.packetPath_zero a.start z κ hi]
  rw [← h0]
  refine (replaceV_eq (low := c.marked a.start i) (z := a.point z κ i) (w := (c.packetPath z κ).base i) rfl ?_ _).trans
    (replaceV_self ..)
  intro j hj
  simp only [point,Candidate.state,restored,replaceV,ite_eq_right hj]

variable {a} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {z : X → c.Path} {y : Y → c.Path}
  {κ : X → ℕ → Packets D r → ℝ} {κ' : Y → ℕ → Packets D r → ℝ}

namespace Trials

variable (q : a.Trials z κ L H B C) (q' : a.Trials y κ' L H B C)
include q q'

theorem gap_eq (x : X) (u : Y) (hi : i < c.N) (hl : c.marked a.start i ∈ A) :
    chartGap ν A (L i) (fun j => tolerance (r j)) a.β d
      (a.point (z x) (κ x) i) (a.point (y u) (κ' u) i)
      (a.error (z x) (κ x) i) (a.error (y u) (κ' u) i) =
    a.trialGap A (L i) d (z x) (y u) (κ x) (κ' u) i := by
  rw [chartGap,← passiveGap_trimmed hl,a.trimmed (z x) (κ x) hi.le,
    a.trimmed (y u) (κ' u) hi.le]
  unfold point error
  rw [q.section_energy x hi,q'.section_energy u hi]
  rfl

theorem compare (x : X) (u : Y) (hi : i < c.N)
    (b : ParameterScale ν H e (phase D r (a.ρ i)) (L i))
    (hl : c.marked a.start i ∈ A)
    (ha : ∀ j ∈ A, ‖c.read i j.val (z x) - c.read i j.val (y u)‖ ≤ d)
    (hδ : 0 < δ)
    (hr : δ^2 + energyFactor a.β H * (∑ j, tolerance (r j)) ≤ c.margin a.β (z x) i)
    (ht : t ∈ Icc 0 a.T) (hs : s ∈ Icc 0 a.T) :
    let K := Damping.Arcs.ceiling H
    let M₁ := chartMoment H
    let Δ := chartFactor A a.β M₁ δ * a.trialGap A (L i) d (z x) (y u) (κ x) (κ' u) i
    let Z := a.arc (z x) (κ x) i
    let W := a.arc (y u) (κ' u) i
    |rigidity ν a.β Z t - rigidity ν a.β W t| ≤ stiffnessConstant K a.T M₁ * Δ ∧
    |loss ν (phase D r (a.ρ i)) Z 0 t - loss ν (phase D r (a.ρ i)) W 0 s| ≤
      e * (lossConstant K a.T M₁ * Δ * t + durationConstant K a.T M₁ * |t-s|) := by
  dsimp only
  rw [← q.gap_eq q' x u hi hl]
  refine OnArc.chart_compare
    ((c.packetPath (z x) (κ x)).trajectory_solves a.elastic a.damping a.time
      (c.marked a.start) a.θ i)
    ((c.packetPath (y u) (κ' u)).trajectory_solves a.elastic a.damping a.time
      (c.marked a.start) a.θ i)
    ((q.window x).profile i hi) b
    (Candidate.trajectory_initial ..) (Candidate.trajectory_initial ..)
    ((q.section_energy x hi).trans_le ((q.window x).energy i hi))
    ((q'.section_energy u hi).trans_le ((q'.window u).energy i hi))
    (q.inside x i hi.le) (q'.inside u i hi.le) (q.small x hi) (q'.small u hi) hl ?_
    (by rw [← sq_abs,q.sign i hi.le,one_pow]) hδ (q.orientation x hi hr)
    (q'.orientation u hi (δ := 0) (by simpa using q'.reserve u i hi)) ht hs
  rw [a.trimmed _ _ hi.le,a.trimmed _ _ hi.le]
  exact ha

end Trials
end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
