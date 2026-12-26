module

public import Kirchhoff.Slow.PlanarLinks
public import Kirchhoff.Slow.WordSolvers
public import Kirchhoff.Dynamics.MarkedWords
public import Kirchhoff.Cascade.MarkTemplates
public import Kirchhoff.Dynamics.PlanarArcs

@[expose] public section

/-!
# The four periodic vertices of a generation

The two high and two low stay lengths here are the actual floor counts of
the limiting schedules. Each periodic solution is marked in its supporting
pair. On the nominal pattern the last solution is the first with a rescaled
clock. The statement about the two planar joins uses the actual periodic
solutions at all four vertices as inputs, so it also applies to solutions
obtained by reducing the three-mode end equations to their invariant planes.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain

open Itinerary Cascade Certificate Certificate.Symbolic Modal.Mark Planar
open Filter Topology

theorem Shadow.doubled_duration {h : Nearby.Freq} {p : ℤ → Node} {m : ℕ}
    {a : ℤ → Plane} (ha : Shadow (Nearby.returnMap h) p a m) :
    Nearby.doubledTime h p m (a 0) = fullTime h a m := by
  rw [Nearby.doubledTime_eq ha.orbit ha.periodic, fullTime, FlightTails.clock_nat,
    Nearby.wordDuration_eq_sum ha.orbit]


namespace Pattern

open Factors

variable (w : AllRows)

def highCount (ε : ℝ) (j : Letter) : ℕ := WordSolvers.count w j (high j) ε

def lowCount (ε : ℝ) (j : Letter) : ℕ := WordSolvers.count w j (low j) ε

def code (ε : ℝ) (i : Fin 4) : ℤ → Node :=
  if i = 0 then left .F else
  if i = 1 then right .F (highCount w ε .F) (lowCount w ε .F) else
  if i = 2 then left .G else
    right .G (highCount w ε .G) (lowCount w ε .G)

def hits (ε : ℝ) (i : Fin 4) : ℕ :=
  if i = 0 then (low .F).hits else
  if i = 1 then cycle .F (highCount w ε .F) (lowCount w ε .F) else
  if i = 2 then (low .G).hits else
    cycle .G (highCount w ε .G) (lowCount w ε .G)

def freq (ε : ℝ) (i : Fin 4) : Nearby.Freq :=
  if i = 0 then before (dilation ε) .F else
  if i = 1 then after (dilation ε) .F else
  if i = 2 then before (dilation ε) .G else after (dilation ε) .G


theorem path (ε : ℝ) (i : Fin 4) : Itinerary.Path (code w ε i) := by
  fin_cases i
  · exact path_left .F
  · exact path_right .F _ _
  · exact path_left .G
  · exact path_right .G _ _

theorem periodic (ε : ℝ) (i : Fin 4) :
    Function.Periodic (code w ε i) (hits w ε i : ℤ) := by
  have ha (j : Letter) (r s : ℕ) :
      Function.Periodic (right j r s) (cycle j r s : ℤ) := by
    rw [cycle_cast]
    exact period_alternating _ _ _
  fin_cases i
  · exact period_left .F
  · exact ha .F _ _
  · exact period_left .G
  · exact ha .G _ _

theorem freq_key (ε : ℝ) (i : Fin 4) :
    (MarkTemplates.key (dilation ε) false
      (Profile.nominal (dilation ε) 1 (18/5) i)).2 = freq ε i := by
  funext k
  fin_cases i <;> fin_cases k <;>
    norm_num [MarkTemplates.key, MarkTemplates.offset, Profile.nominal, Profile.template,
      endpoint, freq, before, after, Physical.frequencies, pair]

theorem freq_marks (ε : ℝ) (i : Fin 4) :
    atMark (nominal (dilation ε)) i = freq ε i := by
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := at_vertices (dilation ε)
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃


/-- Every stay, including the finite intermediate turns, is nonempty.
The tests at this detuning hold throughout independent neighborhoods. -/
structure Prepared (ε : ℝ) : Prop where
  positive : 0 < ε
  grows : 1 < dilation ε
  below : dilation ε < 18/5
  long : ∀ j, WordSolvers.long w j 0 ε
  neighborhoods : ∀ i, ∀ᶠ h in 𝓝 (freq ε i), Ready h

theorem prepare : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Prepared w ε := by
  filter_upwards [WordSolvers.both w 0, ready_both w] with ε hε hr
  refine ⟨hε.1.1,hε.1.2.1,hε.1.2.2,fun j => (hε.2 j).1,?_⟩
  intro i
  fin_cases i
  · exact (hr .F).1
  · exact (hr .F).2
  · exact (hr .G).1
  · exact (hr .G).2

variable {w} {ε : ℝ}

theorem Prepared.ready (hw : Prepared w ε) (i : Fin 4) : Ready (freq ε i) :=
  (hw.neighborhoods i).self_of_nhds

theorem Prepared.counts (hw : Prepared w ε) (j : Letter) :
    0 < highCount w ε j ∧ 0 < lowCount w ε j :=
  WordSolvers.counts w j (hw.long j)


theorem Prepared.hits_pos (hw : Prepared w ε) (i : Fin 4) : 0 < hits w ε i := by
  fin_cases i
  · exact (low .F).hits_pos
  · exact cycle_pos .F (hw.counts .F).1
  · exact (low .G).hits_pos
  · exact cycle_pos .G (hw.counts .G).1

def Vertices (w : AllRows) (ε : ℝ) (a : Fin 4 → ℤ → Plane) : Prop :=
  ∀ i, SectionOrbit (Nearby.returnMap (freq ε i)) (code w ε i) (a i)

theorem Prepared.vertices (hw : Prepared w ε) :
    ∃! a, Vertices w ε a := by
  choose a ha hu using fun i => (hw.ready i).tested.unique (path w ε i)
  exact ⟨a,ha,fun b hb => funext fun i => hu i _ (hb i)⟩

variable {a : Fin 4 → ℤ → Plane}

theorem Vertices.shadow (ha : Vertices w ε a) (hw : Prepared w ε) (i : Fin 4) :
    Shadow (Nearby.returnMap (freq ε i)) (code w ε i) (a i) (hits w ε i) :=
  Chain.shadow (hw.ready i).tested (hw.ready i).area (path w ε i)
    (ha i) (hw.hits_pos i) (periodic w ε i)


/-- Only the nominal final join is a uniform time rescaling of vertex zero. -/
theorem Vertices.terminal (ha : Vertices w ε a) (hw : Prepared w ε) :
    Shadow (Nearby.returnMap (after (dilation ε) .G)) (left .F) (a 0) (low .F).hits ∧
    fullTime (after (dilation ε) .G) (a 0) (low .F).hits =
      fullTime (freq ε 0) (a 0) (hits w ε 0) / dilation ε ∧
    ∀ t : ℝ, FlightTails.path (after (dilation ε) .G) (a 0 0) t =
      FlightTails.path (freq ε 0) (a 0 0) (dilation ε * t) := by
  have hd := zero_lt_one.trans hw.grows
  exact ⟨(ha.shadow hw 0).dilate ((hw.ready 0).positive 0) hd,
    fullTime_dilate ((hw.ready 0).positive 0) hd (ha 0) _,
    fun t => Nearby.G_dilate (dilation ε) (freq ε 0) _ t⟩


/-- Physical phase, period and the nondegenerate marked branch are obtained
from the same signed word composition as the periodic vertex. -/
theorem Vertices.marked (ha : Vertices w ε a) (hw : Prepared w ε) (i : Fin 4) :
    ∃ q : Params (0 : Fin 2), ∃ b : Branch (0 : Fin 2) 0, ∃ t : ℝ,
      q.1 = Nearby.settings (freq ε i) ∧ q ∈ b.source ∧
      0 < b.time q ∧ b.map q = q.2 ∧
      (∀ u, fderiv ℝ (b.flight q.1) q.2 u = u → u = 0) ∧
      b.time q = fullTime (freq ε i) (a i) (hits w ε i) ∧
      t ∈ Set.Ico 0 (b.time q) ∧
      Modal.Mark.start q = FlightTails.path (freq ε i) (a i 0) t := by
  have hh := (hw.ready i).positive
  have ht := (hw.ready i).tested
  have hs := ha.shadow hw i

  obtain ⟨φ,b,_,hφ,hb,hτ,hpos,hfix,_,_,_,_,hd⟩ :=
    Nearby.word_conjugacy hh ht hs.path hs.orbit hs.pos hs.code
  refine ⟨φ.param (a i 0),b,φ.shift (a i 0),rfl,hb,hpos (b.time_mem _ hb),hfix,?_,
    ?_,by rw [hτ]; exact hφ, φ.start_eq.self_of_nhds⟩
  · exact φ.transfer_kernel (hh 0) (hs.orbit.inBox 0).x_pos hd
      (Nearby.trivial_saddle_kernel (Nearby.doubled_area hh hs.orbit hs.periodic)
        (Nearby.doubled_saddle hh ht hs.path hs.orbit hs.pos hs.code))
  · rw [hτ, ← Nearby.doubledTime_eq hs.orbit hs.periodic, hs.doubled_duration]

theorem Prepared.marked (hw : Prepared w ε) (i : Fin 4) :
    ∃ q : Params (0 : Fin 2), ∃ b : Branch (0 : Fin 2) 0,
      q.1 = ((1/2000,1001/2000), (MarkTemplates.key (dilation ε) false
        (Profile.nominal (dilation ε) 1 (18/5) i)).2) ∧
      q ∈ b.source ∧ 0 < b.time q ∧ b.map q = q.2 ∧
      ∀ u, fderiv ℝ (b.flight q.1) q.2 u = u → u = 0 := by
  obtain ⟨_,ha,_⟩ := hw.vertices
  obtain ⟨q,b,_,hq,hb,ht,hfix,hk,_⟩ := ha.marked hw i
  rw [freq_key]
  exact ⟨q,b,hq,hb,ht,hfix,hk⟩


/-- Both the linear splitting and actual transverse arcs hold for the
same two-sided orbit on the splice. -/
structure Joined (w : AllRows) (ε : ℝ) (j : Letter) (h : Nearby.Freq)
    (u : ℤ → Plane) (z : Transverse.Path) (v : ℤ → Plane) : Prop where
  link : Link (Nearby.returnMap h) j (highCount w ε j) (lowCount w ε j) u z v
  arcs : Planar.Connection (Nearby.returnMap h)
    (alternating j (highCount w ε j) (lowCount w ε j))
    (fun _ => low (other j)) u v z

theorem Prepared.joined (hw : Prepared w ε) (j : Letter) {h : Nearby.Freq}
    (hr : Ready h) {u v : ℤ → Plane}
    (hu : SectionOrbit (Nearby.returnMap h) (right j (highCount w ε j) (lowCount w ε j)) u)
    (hv : SectionOrbit (Nearby.returnMap h) (left (other j)) v) :
    ∃! z : Transverse.Path, Joined w ε j h u z v := by
  obtain ⟨z,hz⟩ := hr.tested.connect hr.positive
    (σ := alternating j (highCount w ε j) (lowCount w ε j)) (τ := fun _ => low (other j)) hu hv
  have hlink := join hr.tested hr.area (hw.counts j).1 (hw.counts j).2 hu hv hz.orbit
  exact ⟨z,⟨hlink,hz⟩,
    fun _ hx => BoundedContinuousFunction.ext (congrFun (hlink.unique _ hx.link.orbit))⟩


/-- Both connections use the four prescribed saddle orbits. There is no
additional unknown at the final target. -/
theorem Vertices.planar_links (ha : Vertices w ε a) (hw : Prepared w ε) :
    (∃! z, Joined w ε .F (freq ε 1) (a 1) z (a 2)) ∧
    (∃! z, Joined w ε .G (freq ε 3) (a 3) z (a 0)) :=
  ⟨hw.joined .F (hw.ready 1) (ha 1) (ha 2),
    hw.joined .G (hw.ready 3) (ha 3) (ha.terminal hw).1.orbit⟩

theorem prepare_both (w : AllRows) {Q : Letter → ℝ → Prop}
    (hQ : ∀ j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Q j ε) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Prepared w ε ∧ ∀ j, Q j ε :=
  (prepare w).and (eventually_all.mpr hQ)

theorem choose_both (w : AllRows) {Q : Letter → ℝ → Prop}
    (hQ : ∀ j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Q j ε) :
    ∃ ε, Prepared w ε ∧ ∀ j, Q j ε :=
  (prepare_both w hQ).exists

end Pattern

end Kirchhoff.Slow.Chain
