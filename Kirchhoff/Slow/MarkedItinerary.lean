module

public import Kirchhoff.Slow.PlanarMarks
public import Kirchhoff.Cascade.ActiveSections

@[expose] public section

/-!
# Continued marks of the two planar links

The nominal vertices use the same codes and return times as the two
transverse planar connections. Their continued data live on a common
open set of marked frequency pairs. The branch of each active section is
then obtained in the correct edge dimension, before any passive tests.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain.Pattern

open Itinerary Cascade Certificate Certificate.Symbolic Modal Modal.Mark Planar
open Cascade.Factors Cascade.MarkTemplates Filter Set
open scoped Topology ContDiff

/-- The normalized key of a nominal periodic orbit. -/
def vertexKey (ε : ℝ) (r : Fin 4) : Key :=
  key (dilation ε) false (Profile.nominal (dilation ε) 1 (18/5) r)

/-- A continuation tied to the four chosen symbolic orbits. In particular,
its phase and period are specified at the nominal parameters. -/
structure Marks (w : AllRows) (ε : ℝ) (x : Fin 4 → ℤ → Plane) where
  V : Set Key
  y : Key → Pair
  T : Key → ℝ
  B : Fin 4 → Return
  e : Fin 4 → Fin 2 → ℝ
  unit : ∀ r j, e r j ^ 2 = 1
  isOpen : IsOpen V
  near : ∀ r, V ∈ 𝓝 (vertexKey ε r)
  continuous : ContinuousOn y V
  duration : ContinuousOn T V
  pos : ∀ k ∈ V, 0 < T k
  section_mem : ∀ k ∈ V, y k ∈ sectionSet (1/2000) (1001/2000) 0
  returns : ∀ k ∈ V, flow (1/2000) k.2 (y k) (T k) = y k
  nominal : ∀ r, let k := vertexKey ε r
    T k = fullTime (freq ε r) (x r) (hits w ε r) ∧
    ∃ s ∈ Ico 0 (T k), y k = reflectPairs (e r) (FlightTails.path (freq ε r) (x r 0) s)
  smooth : ∀ r, ContDiffOn ℝ ∞ (fun h => y (r,h)) {h | (r,h) ∈ V} ∧
    ContDiffOn ℝ ∞ (fun h => T (r,h)) {h | (r,h) ∈ V}
  branch : ∀ k ∈ V, let q := atSection (1/2000) (1001/2000) k.2 (y k)
    q ∈ (B k.1).source ∧ (B k.1).time q = T k ∧ (B k.1).map q = q.2 ∧
      ((B k.1).sectionDerivative q).IsInvertible

variable {w : AllRows} {ε : ℝ} {x : Fin 4 → ℤ → Plane}

/-- The nondegeneracy needed for continuation follows from the marked
doubled returns of those very same symbolic vertices. -/
theorem marks_of_branches (e : Fin 4 → Fin 2 → ℝ) (he : ∀ r j, e r j ^ 2 = 1)
    (hm : ∀ i, ∃ q : MarkTemplates.Point, ∃ b : Return, ∃ t : ℝ,
      q.1 = Nearby.settings (freq ε i) ∧ q ∈ b.source ∧
      0 < b.time q ∧ b.map q = q.2 ∧
      (∀ u, fderiv ℝ (b.flight q.1) q.2 u = u → u = 0) ∧
      b.time q = fullTime (freq ε i) (x i) (hits w ε i) ∧
      t ∈ Ico 0 (b.time q) ∧
      start q = reflectPairs (e i) (FlightTails.path (freq ε i) (x i 0) t)) :
    ∃ M : Marks w ε x, M.e = e := by
  choose q b s hq hb ht hfix hk htime hphase hstart using hm
  have H (r : Fin 4) :
      (q r).1 = ((1/2000,1001/2000), (vertexKey ε r).2) ∧
      q r ∈ (b r).source ∧ 0 < (b r).time (q r) ∧ (b r).map (q r) = (q r).2 ∧
      ∀ u, fderiv ℝ ((b r).flight (q r).1) (q r).2 u = u → u = 0 := by
    rw [vertexKey, freq_key]
    exact ⟨hq r, hb r, ht r, hfix r, hk r⟩
  obtain ⟨V, y, T, ho, hV, hy, hT, hpos, hsec, hret, hmark, hsm, hbr⟩ :=
    continue_four q b H
  refine ⟨⟨V, y, T, b, e, he, ho, hV, hy, hT, hpos, hsec, hret, ?_, hsm, hbr⟩, rfl⟩
  intro r
  dsimp only [vertexKey]
  rw [(hmark r).1, (hmark r).2]
  exact ⟨htime r, s r, hphase r, hstart r⟩

theorem Vertices.marks (hx : Vertices w ε x) (hw : Prepared w ε) :
    Nonempty (Marks w ε x) := by
  refine (marks_of_branches (w := w) (ε := ε) (x := x) (fun _ => 1)
    (by simp) ?_).nonempty
  intro i
  obtain ⟨q, b, t, hq, hb, ht, hfix, hk, htime, hphase, hstart⟩ := hx.marked hw i
  refine ⟨q, b, t, hq, hb, ht, hfix, hk, htime, hphase, ?_⟩
  rw [hstart]
  ext j <;> simp [reflectPairs]

/-- Both nominal transverse planar connections and the four continued
returns are defined for the same symbolic vertices. -/
theorem marked_generations (w : AllRows) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Prepared w ε ∧
      ∃! x, Vertices w ε x ∧ Nonempty (Marks w ε x) ∧
        (∃! z, Joined w ε .F (freq ε 1) (x 1) z (x 2)) ∧
        (∃! z, Joined w ε .G (freq ε 3) (x 3) z (x 0)) := by
  filter_upwards [prepare w] with ε hw
  obtain ⟨x, hx, hu⟩ := hw.vertices
  exact ⟨hw, x, ⟨hx, hx.marks hw, hx.planar_links hw⟩, fun y hy => hu y hy.1⟩

/-- On any common admissible edge set, every physical period and every
actual section can be realized, with no restriction on the period of the
factor array. -/
theorem Marks.realize (M : Marks w ε x) (hw : Prepared w ε)
    {S : Set EdgeData} (hV : ∀ d, MapsTo (key (dilation ε) d) S M.V)
    {p : ℕ} [NeZero p] {b : Values p}
    (hb : ∀ m, edgeData (dilation ε) 1 (18/5) b m ∈ S) :
    let a := dilation ε
    (∀ m, 0 < physicalDuration a 1 (18/5) b M.T m ∧
      Function.Periodic (flow (1/2000) (markFreq a 1 (18/5) b m)
        (M.y (MarkTemplates.atMark a 1 (18/5) b m))) (physicalDuration a 1 (18/5) b M.T m)) ∧
    ∀ r, ActiveSection a 1 (18/5) (1/2000) (1001/2000) b M.B M.y M.T r := by
  have ha := zero_lt_one.trans hw.grows
  exact ⟨fun m => ⟨physicalDuration_pos ha hb hV M.pos m, physical_period hb hV M.returns m⟩,
    active_section ha M.pos M.section_mem M.branch (atMark_mem hb hV)⟩

/-- One compact perturbation range also controls both incident periods,
with every factor allowed to vary independently in the open box. -/
theorem Marks.compact (M : Marks w ε x) (hw : Prepared w ε) {U : Set EdgeData}
    (hU : ∀ r : Fin 4, Profile.template (dilation ε) 1 (18/5) r ⁻¹' U ∈ 𝓝 (fun _ => 1)) :
    let a := dilation ε
    ∃ lo hi : ℝ, 0 < lo ∧ lo < 1 ∧ 1 < hi ∧
      ∃ S : Set EdgeData, IsCompact S ∧ S ⊆ U ∧ (∀ d, MapsTo (key a d) S M.V) ∧
        (∀ (p : ℕ) [NeZero p], ∀ b : Values p, b ∈ box lo hi →
          ∀ m, edgeData a 1 (18/5) b m ∈ S) ∧
        ∃ L D : ℝ, 0 < L ∧ 1 ≤ D ∧
          ∀ d e, e ∈ S → L ≤ MarkTemplates.duration a M.T d e ∧ MarkTemplates.duration a M.T d e ≤ D := by
  have ha := zero_lt_one.trans hw.grows
  obtain ⟨lo, hi, hlo, hl, hh, S, hc, hs, hm, hb⟩ :=
    MarkTemplates.compact_box ha 1 (18/5) hU M.near
  refine ⟨lo, hi, hlo, hl, hh, S, hc, hs, hm, hb, ?_⟩
  exact uniform_duration hc (fun d => continuousOn_duration _ M.duration (hm d))
    (fun d _ he => duration_pos ha M.pos (hm d he))

end Kirchhoff.Slow.Chain.Pattern
