module

public import Kirchhoff.Slow.Chain
public import Kirchhoff.Certificate.FlightTails
public import Kirchhoff.Dynamics.Dilation

@[expose] public section

/-!
# The planar connections following the two replacements

Each endpoint is characterized by its own itinerary in its supporting
two-mode system. At either planar splice the left endpoint is the right
periodic itinerary of the preceding replacement, and the right endpoint
is the source itinerary of the following replacement. The construction
uses exactly those two solutions of the section equations. The two
supports may vary independently, with a common assignment of frequencies
on repeated labels.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain

open Itinerary Cascade Cascade.Letter Certificate Certificate.Symbolic Planar
open Filter Topology Set

/-- Number of elementary section hits in the alternating period. -/
def cycle (j : Letter) (r s : ℕ) : ℕ :=
  r * (high j).hits + s * (low j).hits

@[simp] theorem cycle_cast (j : Letter) (r s : ℕ) :
    (cycle j r s : ℤ) = cycleHits j r s := by
  simp [cycle, cycleHits]

theorem cycle_pos (j : Letter) {r s : ℕ} (hr : 0 < r) :
    0 < cycle j r s :=
  lt_of_lt_of_le (Nat.mul_pos hr (high j).hits_pos) (Nat.le_add_right ..)

variable {F : SectionMap} {p : ℤ → Node} {a b z : ℤ → Plane} {m : ℕ}
  {j : Letter} {r s : ℕ}

/-- Periodicity, uniqueness and the saddle test hold on the same orbit.
All positive powers retain the saddle type. -/
structure Shadow (F : SectionMap) (p : ℤ → Node) (a : ℤ → Plane) (m : ℕ) : Prop where
  path : Itinerary.Path p
  orbit : SectionOrbit F p a
  pos : 0 < m
  code : Function.Periodic p (m : ℤ)
  periodic : Function.Periodic a (m : ℤ)
  unique : ∀ b, SectionOrbit F p b → b = a
  saddle : Hyperbolic.Saddle (Hyperbolic.advance (linear F p a) m)
  iterates : ∀ n : ℕ, 0 < n →
    Hyperbolic.Saddle (Hyperbolic.advance (linear F p a) m)^[n]

theorem shadow (ht : Tested F) (hd : ConservesArea F) (hp : Itinerary.Path p)
    (ha : SectionOrbit F p a) (hm : 0 < m) (hper : Function.Periodic p (m : ℤ)) :
    Shadow F p a m :=
  ⟨hp,ha,hm,hper,ht.periodic hp ha hper,
    fun _ hb => (ht.unique hp).unique hb ha, ht.saddle hd hp ha hm hper,
    fun _ hn => ht.saddle_iterate hd hp ha hm hper hn⟩

/-- The marker criterion rules out coincidences even if signs are chosen
independently at every hit and the marked phase is shifted. -/
theorem distinct_shadows (hr : 0 < r) (hs : 0 < s)
    (ha : SectionOrbit F (right j r s) a) (hb : SectionOrbit F (left (other j)) b)
    (k : ℤ) : ¬ ∀ n : ℤ, |(a n).1| = |(b (n+k)).1| := by
  intro he
  apply distinct_markers j hr hs k
  intro n
  have h : (right j r s n).val = 46 ↔ (left (other j) (n+k)).val = 46 := by
    rw [← ha.marker n, ← hb.marker (n+k), he]
  exact ⟨fun e => Fin.ext (h.mp (congrArg Fin.val e)),
    fun e => Fin.ext (h.mpr (congrArg Fin.val e))⟩


/-- The complete connecting code, the two precise periodic shadows, and
the complementary bounded half-line tangent spaces. The decay constants
are independent of the lengths of the alternating stays. -/
structure Link (F : SectionMap) (j : Letter) (r s : ℕ)
    (a z b : ℤ → Plane) : Prop where
  past : Shadow F (right j r s) a (cycle j r s)
  future : Shadow F (left (other j)) b (high j).hits
  distinct : ∀ k : ℤ, ¬ ∀ n : ℤ, |(a n).1| = |(b (n+k)).1|
  orbit : SectionOrbit F (planar j r s) z
  unique : ∀ w, SectionOrbit F (planar j r s) w → w = z
  negative : ∀ d : ℕ, dist (z (-1-d)) (a (-1-d)) ≤
    frameCost * (2 * Section.radius * Table.rate ^ d)
  nonneg : ∀ d : ℕ, dist (z d) (b d) ≤
    frameCost * (2 * Section.radius * Table.rate ^ d)
  transverse : ∀ k, Hyperbolic.Splitting (linear F (planar j r s) z) k
  inverse : Bilateral.HasInverse (fun n => fderiv ℝ (F (planar j r s n)) (z n))
    (fun _ => 1) (frameCost * (481 / 19) * frameCost)


/-- No choice of a second nearby periodic orbit is involved. -/
theorem join (ht : Tested F) (hd : ConservesArea F)
    (hr : 0 < r) (hs : 0 < s)
    (ha : SectionOrbit F (right j r s) a) (hb : SectionOrbit F (left (other j)) b)
    (hz : SectionOrbit F (planar j r s) z) : Link F j r s a z b := by
  have hp := path_planar j r s
  have hpast : Function.Periodic (right j r s) (cycle j r s : ℤ) := by
    rw [cycle_cast]
    exact period_alternating j r s
  have hfut := period_left (other j)
  rw [low_other] at hfut
  refine ⟨shadow ht hd (path_right j r s) ha (cycle_pos j hr) hpast,
    shadow ht hd (path_left _) hb (high j).hits_pos hfut,
    distinct_shadows hr hs ha hb, hz, fun _ hw => (ht.unique hp).unique hw hz,
    ?_, ?_, ht.splitting hd hp hz, ht.unweighted hp hz⟩
  · exact fun d => ht.locality hp hz ha (-1-d) d
      (fun _ _ hk => planar_negative (by omega) j r s)
  · exact fun d => ht.locality hp hz hb d d
      (fun _ hk _ => planar_nonneg (by omega) j r s)

theorem join_unique (ht : Tested F) (hd : ConservesArea F)
    (hr : 0 < r) (hs : 0 < s)
    (ha : SectionOrbit F (right j r s) a) (hb : SectionOrbit F (left (other j)) b) :
    ∃! z, Link F j r s a z b := by
  obtain ⟨z,hz,hu⟩ := ht.unique (path_planar j r s)
  exact ⟨z,join ht hd hr hs ha hb hz,fun w hw => hu w hw.orbit⟩


variable {h : Nearby.Freq} {d : ℝ}

/-- A single frequency test works for every itinerary. -/
structure Ready (h : Nearby.Freq) : Prop where
  tested : Tested (Nearby.returnMap h)
  area : ConservesArea (Nearby.returnMap h)
  positive : ∀ i, 0 < h i

theorem ready (r : AllRows) : ∀ᶠ h in 𝓝 Physical.frequencies, Ready h :=
  (Planar.transfer r.raw_bounds).mono fun _ hv => ⟨hv.1,hv.2.1,hv.2.2⟩

theorem ready_open (r : AllRows) :
    ∀ᶠ h in 𝓝 Physical.frequencies, ∀ᶠ q in 𝓝 h, Ready q :=
  (ready r).eventually_nhds

theorem section_dilate (hh : 0 < h 0) (hd : 0 < d) :
    SectionOrbit (Nearby.returnMap (d • h)) p a ↔ SectionOrbit (Nearby.returnMap h) p a := by
  constructor
  · intro ha
    refine ⟨ha.1, fun n => ?_⟩
    exact (ha.2 n).trans (Nearby.returnMap_dilate hh hd (ha.nonzero n).1 _)
  · intro ha
    refine ⟨ha.1, fun n => ?_⟩
    exact (ha.2 n).trans (Nearby.returnMap_dilate hh hd (ha.nonzero n).1 _).symm

/-- Dilation changes all arc times by the same reciprocal factor. -/
theorem section_dilate_time (hh : 0 < h 0) (hd : 0 < d)
    (ha : SectionOrbit (Nearby.returnMap h) p a) (n : ℤ) :
    Nearby.time (d • h) (a n) = Nearby.time h (a n) / d :=
  Nearby.time_dilate hh hd (ha.nonzero n).1

theorem section_dilate_linear (hh : 0 < h 0) (hd : 0 < d)
    (ha : SectionOrbit (Nearby.returnMap h) p a) :
    linear (Nearby.returnMap (d • h)) p a = linear (Nearby.returnMap h) p a := by
  funext n
  unfold linear
  rw [Nearby.fderiv_returnMap_dilate hh hd (ha.nonzero n).1]

theorem Shadow.dilate (ha : Shadow (Nearby.returnMap h) p a m) (hh : 0 < h 0) (hd : 0 < d) :
    Shadow (Nearby.returnMap (d • h)) p a m := by
  refine ⟨ha.path,(section_dilate hh hd).mpr ha.orbit,ha.pos,ha.code,ha.periodic,
    fun _ hb => ha.unique _ ((section_dilate hh hd).mp hb),?_,?_⟩
  · rw [section_dilate_linear hh hd ha.orbit]
    exact ha.saddle
  · rw [section_dilate_linear hh hd ha.orbit]
    exact ha.iterates


/-- A fixed physical return for every incident edge. This period need not
be primitive. Doubling restores both signs. -/
def fullTime (h : Nearby.Freq) (a : ℤ → Plane) (m : ℕ) : ℝ :=
  2 * FlightTails.clock h a m

theorem Shadow.physical (ha : Shadow (Nearby.returnMap h) p a m) (hh : 0 < h 0) :
    0 < fullTime h a m ∧
    Function.Periodic (Modal.flow (1/2000) h (Physical.initial (a 0))) (fullTime h a m) :=
  FlightTails.doubled_period hh ha.orbit (Int.natCast_pos.mpr ha.pos)
    (by simpa only [zero_add] using ha.periodic 0)

theorem fullTime_dilate (hh : 0 < h 0) (hd : 0 < d)
    (ha : SectionOrbit (Nearby.returnMap h) p a) (m : ℕ) :
    fullTime (d • h) a m = fullTime h a m / d := by
  rw [fullTime, fullTime, FlightTails.clock_nat, FlightTails.clock_nat,
    mul_div_assoc, Finset.sum_div]
  exact congrArg (2 * ·) (Finset.sum_congr rfl fun _ _ => section_dilate_time hh hd ha _)


theorem Shadow.shared (ω : Label → ℝ) (l : ℕ)
    (ha : Shadow (Nearby.returnMap (atMark ω (l+1))) p a m)
    (hh : 0 < atMark ω (l+1) 0) :
    0 < fullTime (atMark ω (l+1)) a m ∧
    Function.Periodic (Modal.flow (1/2000) (onSupport ω (activeAt l))
      (Modal.liftState (embedMark (l+1) (activeAt l) Finset.subset_union_right)
        (Physical.initial (a 0)))) (fullTime (atMark ω (l+1)) a m) ∧
    Function.Periodic (Modal.flow (1/2000) (onSupport ω (activeAt (l+1)))
      (Modal.liftState (embedMark (l+1) (activeAt (l+1)) Finset.subset_union_left)
        (Physical.initial (a 0)))) (fullTime (atMark ω (l+1)) a m) :=
  ⟨(ha.physical hh).1,shared_period ω l (ha.physical hh).2⟩

/-- Frequencies of the pair just before a three-mode replacement. -/
def before (d : ℝ) : Letter → Nearby.Freq
  | .F => Physical.frequencies
  | .G => pair d (18 / 5)

/-- Frequencies of the pair after a replacement and on the planar link. -/
def after (d : ℝ) : Letter → Nearby.Freq
  | .F => pair d (18 / 5)
  | .G => d • Physical.frequencies

theorem pair_nominal : pair 1 (18 / 5) = Physical.frequencies := by
  funext i
  fin_cases i <;> rfl


theorem at_vertices (d : ℝ) :
    atMark (nominal d) 0 = before d .F ∧
    atMark (nominal d) 1 = after d .F ∧
    atMark (nominal d) 2 = before d .G ∧
    atMark (nominal d) 3 = after d .G ∧
    atMark (nominal d) 4 = d • before d .F := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := four_pairs d
  have he : pair d (d * (18 / 5)) = d • Physical.frequencies := by
    rw [← pair_nominal]
    funext i
    fin_cases i <;> simp [pair]
  exact ⟨h₀.trans pair_nominal,h₁,h₂,h₃.trans he,h₄.trans he⟩

theorem tendsto_dilation :
    Tendsto dilation (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hc : Continuous dilation := continuous_const.add (continuous_id.pow 2)
  simpa [dilation] using (hc.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

theorem tendsto_middle :
    Tendsto (fun ε => pair (dilation ε) (18/5)) (𝓝[>] (0 : ℝ)) (𝓝 Physical.frequencies) := by
  rw [← pair_nominal]
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact tendsto_dilation
  · exact tendsto_const_nhds

theorem tendsto_end :
    Tendsto (fun ε => dilation ε • Physical.frequencies) (𝓝[>] (0 : ℝ))
      (𝓝 Physical.frequencies) := by
  simpa only [one_smul] using tendsto_dilation.smul
    (tendsto_const_nhds (x := Physical.frequencies))


theorem tendsto_before (j : Letter) :
    Tendsto (fun ε => before (dilation ε) j) (𝓝[>] (0 : ℝ)) (𝓝 Physical.frequencies) := by
  cases j
  · exact tendsto_const_nhds
  · exact tendsto_middle

theorem tendsto_after (j : Letter) :
    Tendsto (fun ε => after (dilation ε) j) (𝓝[>] (0 : ℝ)) (𝓝 Physical.frequencies) := by
  cases j
  · exact tendsto_middle
  · exact tendsto_end

/-- Choose the detuning before shrinking the independent parameter boxes.
Every endpoint and planar connection is then tested throughout a neighborhood
of its own two frequencies. -/
theorem ready_both (r : AllRows) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j : Letter,
      (∀ᶠ h in 𝓝 (before (dilation ε) j), Ready h) ∧
      (∀ᶠ h in 𝓝 (after (dilation ε) j), Ready h) := by
  apply eventually_all.mpr
  intro j
  exact ((tendsto_before j).eventually (ready_open r)).and
    ((tendsto_after j).eventually (ready_open r))

/-- Displacement along the first mode is strictly positive at the
section, and the other pair is nonzero as well. -/
theorem section_active (ha : SectionOrbit (Nearby.returnMap h) p a)
    (n : ℤ) (i : Fin 2) :
    (Physical.initial (a n)).1 i ^ 2 + (Physical.initial (a n)).2 i ^ 2 ≠ 0 := by
  have hx := Physical.mode_nonzero (ha.inBox n) i 0
  rw [Physical.modeX, Physical.modeV, Physical.path_zero] at hx
  exact hx

end Kirchhoff.Slow.Chain
