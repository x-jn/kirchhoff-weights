module

public import Kirchhoff.Dynamics.MarkedWords
public import Kirchhoff.Dynamics.PlanarContinuation

@[expose] public section

/-!
# Smooth marked profiles for the planar periodic itineraries

A single return window, an implicit fixed-point family and a single
phase selector work for all sufficiently close frequencies. The smooth
continuation found from the return equation agrees there with the exact
periodic itinerary. The phase and the clock use only the two active
frequencies.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Kirchhoff.Nearby

open Certificate Certificate.Symbolic Itinerary Modal.Mark

variable {h : Freq} {z : Point} {i : Node} {s : ℝ}

/-- Continue a transverse crossing jointly in the two frequencies and
the high-mode initial point. -/
theorem exists_selector (hh : 0 < h 0) (hz : Section.InBox i true z.1 z.2)
    (hx : x ((h, z), s) = 0) (hv : 0 < p ((h, z), s)) :
    ∃ σ : Freq × Point → ℝ, σ (h, z) = s ∧ ContDiffAt ℝ ∞ σ (h, z) ∧
      ∀ᶠ w in 𝓝 (h, z), x (w, σ w) = 0 ∧ 0 < p (w, σ w) ∧
        (0 < w.1 0 → Section.InBox i true w.2.1 w.2.2 → ContDiffAt ℝ ∞ σ w) := by
  have hxD : ContDiffAt ℝ ∞ x ((h, z), s) :=
    contDiffAt_pi.mp (G_smooth h hz s).fst 0
  obtain ⟨σ, hσ, hs, he, hu⟩ := Event.exists_time hxD hx (dx (h, z) s) (mul_pos hh hv).ne'
  have hg : Tendsto (fun w => (w, σ w)) (𝓝 (h, z)) (𝓝 ((h, z), s)) := by
    rw [← hσ]
    exact tendsto_id.prodMk_nhds hs.continuousAt
  have hp := hg.eventually ((p_smooth h hz s).continuousAt.eventually (lt_mem_nhds hv))
  refine ⟨σ, hσ, hs, ?_⟩
  filter_upwards [he, hp, hg.eventually hu.eventually_nhds] with w hw hvw huw
  refine ⟨hw, hvw, fun hw0 hwz => ?_⟩
  have hd : ContDiffAt ℝ ∞ x (w, σ w) :=
    contDiffAt_pi.mp (G_smooth w.1 (z := w.2) hwz (σ w)).fst 0
  obtain ⟨τ, ht, hdτ, heτ, _⟩ := Event.exists_time hd hw (dx w (σ w)) (mul_pos hw0 hvw).ne'
  have hgτ : Tendsto (fun y => (y, τ y)) (𝓝 w) (𝓝 (w, σ w)) := by
    rw [← ht]
    exact tendsto_id.prodMk_nhds hdτ.continuousAt
  apply hdτ.congr_of_eventuallyEq
  filter_upwards [heτ, hgτ.eventually huw] with y hy hyτ
  exact hyτ.mp hy

variable {p : ℤ → Node} {n : ℕ}

/-- Reference initial data of the infinite tested path. -/
def entry (p : ℤ → Node) (h : Freq) : Point := Planar.orbit p h 0

/-- The doubled physical period at the current initial data. -/
def profilePeriod (p : ℤ → Node) (n : ℕ) (h : Freq) : ℝ :=
  2 * wordDuration h p n (entry p h)

theorem entry_inBox (hp : Itinerary.Path p) (ht : Planar.Tested (returnMap h)) :
    Section.InBox (p 0) true (entry p h).1 (entry p h).2 :=
  (Planar.orbit_spec hp ht).inBox 0

theorem entry_smooth (hp : Itinerary.Path p) (hh : 0 < h 0)
    (ht : ∀ᶠ k in 𝓝 h, Planar.Tested (returnMap k)) :
    ContDiffAt ℝ ∞ (entry p) h :=
  Planar.orbit_hit_smooth hp hh ht 0

theorem profilePeriod_smooth (hp : Itinerary.Path p) (hh : 0 < h 0)
    (ht : ∀ᶠ k in 𝓝 h, Planar.Tested (returnMap k)) (n : ℕ) :
    ContDiffAt ℝ ∞ (profilePeriod p n) h := by
  have hg : ContDiffAt ℝ ∞ (fun k => (k, entry p k)) h :=
    contDiffAt_id.prodMk (entry_smooth hp hh ht)
  have hd := (word_smooth hh (Planar.orbit_spec hp ht.self_of_nhds) n).2
  exact contDiffAt_const.mul (hd.comp (f := fun k => (k, entry p k)) h hg)

theorem profilePeriod_pos (hp : Itinerary.Path p) (hh : 0 < h 0)
    (ht : Planar.Tested (returnMap h)) (hn : 0 < n) :
    0 < profilePeriod p n h :=
  mul_pos two_pos (wordDuration_pos hh (Planar.orbit_spec hp ht) hn)

theorem profilePeriod_eq (hp : Itinerary.Path p) (ht : Planar.Tested (returnMap h))
    (hper : Function.Periodic p (n : ℤ)) :
    profilePeriod p n h = doubledTime h p n (entry p h) :=
  (doubledTime_eq (Planar.orbit_spec hp ht)
    (ht.periodic hp (Planar.orbit_spec hp ht) hper)).symm

/-- Evaluation of the physical path at a given phase. -/
def atPhase (p : ℤ → Node) (h : Freq) (s : ℝ) : Modal.State (Fin 2) :=
  G ((h, entry p h), s)

/-- Parameters of the marked section coming from a proposed crossing. -/
def phaseParams (p : ℤ → Node) (h : Freq) (s : ℝ) : Params (0 : Fin 2) :=
  (settings h, read 0 (atPhase p h s))

theorem profilePeriod_returns (hp : Itinerary.Path p) (hh : 0 < h 0)
    (ht : Planar.Tested (returnMap h)) (hper : Function.Periodic p (n : ℤ)) (s : ℝ) :
    Modal.flow (1 / 2000) h (atPhase p h s) (profilePeriod p n h) = atPhase p h s := by
  have ha := Planar.orbit_spec hp ht
  have hf : doubledMap h p n (entry p h) = entry p h :=
    doubledMap_fixed ha (ht.periodic hp ha hper)
  unfold atPhase
  rw [← G_add, add_comm, G_add, profilePeriod_eq hp ht hper,
    doubled_endpoint hh (z := entry p h) (entry_inBox hp ht).x_pos, hf]
  rfl

theorem phase_mem (hp : Itinerary.Path p) (ht : Planar.Tested (returnMap h))
    (hx : x ((h, entry p h), s) = 0) (hv : 0 < Nearby.p ((h, entry p h), s)) :
    atPhase p h s ∈ sectionSet (1 / 2000) (1001 / 2000) 0 :=
  ⟨hx, hv, energy h (z := entry p h) (entry_inBox hp ht) s⟩

variable {b : Branch (0 : Fin 2) 0}

theorem phase_not_zero (hp : Itinerary.Path p) (ht : Planar.Tested (returnMap h))
    (hz : atPhase p h s ∈ sectionSet (1 / 2000) (1001 / 2000) 0) :
    s ≠ 0 := by
  rintro rfl
  have hx : x ((h, entry p h), 0) = 0 := hz.1
  rw [x_zero] at hx
  exact (entry_inBox hp ht).x_pos.ne' hx

theorem phase_returns (hp : Itinerary.Path p) (hh : 0 < h 0)
    (ht : Planar.Tested (returnMap h)) (hper : Function.Periodic p (n : ℤ))
    (hz : atPhase p h s ∈ sectionSet (1 / 2000) (1001 / 2000) 0)
    (hb : phaseParams p h s ∈ b.source) (hw : profilePeriod p n h ∈ b.window) :
    b.time (phaseParams p h s) = profilePeriod p n h ∧
      b.map (phaseParams p h s) = (phaseParams p h s).2 := by
  have he : start (phaseParams p h s) = atPhase p h s := lift_read hz
  have ha : arc (phaseParams p h s) (profilePeriod p n h) = atPhase p h s := by
    unfold arc
    rw [he]
    exact profilePeriod_returns hp hh ht hper s
  have heq : b.time (phaseParams p h s) = profilePeriod p n h := by
    apply (b.unique _ hb _ hw).mp
    change (arc (phaseParams p h s) (profilePeriod p n h)).1 0 = 0
    rw [ha]
    exact hz.1
  refine ⟨heq, ?_⟩
  unfold Branch.map Branch.hit
  rw [heq, ha]
  rfl

theorem saddle_at_phase (hp : Itinerary.Path p) (hh : ∀ i, 0 < h i)
    (ht : Planar.Tested (returnMap h)) (hn : 0 < n) (hper : Function.Periodic p (n : ℤ))
    (hz : atPhase p h s ∈ sectionSet (1 / 2000) (1001 / 2000) 0)
    (hb : phaseParams p h s ∈ b.source)
    (hT : b.time (phaseParams p h s) = profilePeriod p n h) :
    Hyperbolic.Saddle (markedLinear b h (phaseParams p h s).2) := by
  have ha := Planar.orbit_spec hp ht
  have hpa := ht.periodic hp ha hper
  have hdom : entry p h ∈ Physical.domain := (entry_inBox hp ht).x_pos
  obtain ⟨φ, hφ⟩ := exists_phase_at (hh 0) hdom (T := s) hz.1 hz.2.1
  have he : phaseParams p h s = φ.param (entry p h) := by
    rw [← hφ]
    rfl
  rw [he] at hb hT ⊢
  rw [profilePeriod_eq hp ht hper] at hT
  obtain ⟨hd, hτ⟩ := doubled_smooth (hh 0) ha hpa
  have hflow : ∀ᶠ y in 𝓝 (entry p h), G ((h, y), doubledTime h p n y) =
      Physical.initial (doubledMap h p n y) :=
    (Physical.domain_open.eventually_mem hdom).mono fun _ hy => doubled_endpoint (hh 0) hy p n
  have hD := φ.conjugate_derivative hdom (hd.differentiableAt (by simp))
    hτ.continuousAt (doubledMap_fixed ha hpa) hflow hb hT
  exact marked_saddle_of_conjugacy (doubled_saddle hh ht hp ha hn hper)
    (φ.isInvertible_map (hh 0) hdom) hD

/-- Identification of the implicit family and the orbit at a single
frequency pair. -/
structure ProfileAt (p : ℤ → Node) (n : ℕ) {b : Branch (0 : Fin 2) 0} (f : b.Family)
    (S : Freq → ℝ) (h : Freq) : Prop where
  base : settings h ∈ f.base
  phase : S h ∈ Ioo 0 (profilePeriod p n h)
  smooth : ContDiffAt ℝ ∞ S h
  start_eq : start (settings h, f.point (settings h)) = atPhase p h (S h)
  period : b.time (settings h, f.point (settings h)) = profilePeriod p n h
  saddle : Hyperbolic.Saddle (markedLinear b h (f.point (settings h)))

theorem profileAt_of_crossing {f : b.Family} {S : Freq → ℝ}
    (hp : Itinerary.Path p) (hh : ∀ i, 0 < h i) (ht : Planar.Tested (returnMap h))
    (hn : 0 < n) (hper : Function.Periodic p (n : ℤ))
    (ha : settings h ∈ f.base) (hq : (phaseParams p h (S h)).2 ∈ f.patch)
    (hz : atPhase p h (S h) ∈ sectionSet (1 / 2000) (1001 / 2000) 0)
    (hw : profilePeriod p n h ∈ b.window)
    (hs : S h ∈ Ioo 0 (profilePeriod p n h)) (hd : ContDiffAt ℝ ∞ S h) :
    ProfileAt p n f S h := by
  have hb : phaseParams p h (S h) ∈ b.source := f.mem_source _ ha _ hq
  obtain ⟨hT, hfix⟩ := phase_returns hp (hh 0) ht hper hz hb hw
  have he : f.point (settings h) = (phaseParams p h (S h)).2 := (f.unique _ ha _ hq).mp hfix
  refine ⟨ha, hs, hd, ?_, ?_, ?_⟩
  · rw [he]
    exact lift_read hz
  · rw [he]
    exact hT
  · rw [he]
    exact saddle_at_phase hp hh ht hn hper hz hb hT

theorem nearby_positive (hh : ∀ i, 0 < h i) :
    ∀ᶠ k : Freq in 𝓝 h, ∀ i, 0 < k i :=
  eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.tendsto.eventually_const_lt (hh i)

theorem select_phases (hp : Itinerary.Path p) (hh : ∀ i, 0 < h i)
    (ht : ∀ᶠ k in 𝓝 h, Planar.Tested (returnMap k))
    (hz : atPhase p h s ∈ sectionSet (1 / 2000) (1001 / 2000) 0) :
    ∃ S : Freq → ℝ, S h = s ∧ ∀ᶠ k in 𝓝 h, ContDiffAt ℝ ∞ S k ∧
      atPhase p k (S k) ∈ sectionSet (1 / 2000) (1001 / 2000) 0 := by
  have hbox := entry_inBox hp ht.self_of_nhds
  obtain ⟨σ, hσ, _, he⟩ := exists_selector (hh 0) (z := entry p h) (s := s)
    hbox hz.1 hz.2.1
  have hpin : Tendsto (fun k => (k, entry p k)) (𝓝 h) (𝓝 (h, entry p h)) :=
    tendsto_id.prodMk_nhds (entry_smooth hp (hh 0) ht).continuousAt
  refine ⟨fun k => σ (k, entry p k), hσ, ?_⟩
  filter_upwards [nearby_positive hh, ht.eventually_nhds, hpin.eventually he]
    with k hk htk ⟨hx, hv, hd⟩
  refine ⟨?_, phase_mem hp htk.self_of_nhds hx hv⟩
  exact (hd (hk 0) (entry_inBox hp htk.self_of_nhds)).comp
    (f := fun r => (r, entry p r)) k (contDiffAt_id.prodMk (entry_smooth hp (hk 0) htk))

theorem atPhase_smooth {S : Freq → ℝ} (hp : Itinerary.Path p) (hh : 0 < h 0)
    (ht : ∀ᶠ k in 𝓝 h, Planar.Tested (returnMap k)) (hs : ContDiffAt ℝ ∞ S h) :
    ContDiffAt ℝ ∞ (fun k => atPhase p k (S k)) h := by
  have hg := G_smooth h (z := entry p h) (entry_inBox hp ht.self_of_nhds) (S h)
  exact hg.comp (f := fun k => ((k, entry p k), S k)) h
    ((contDiffAt_id.prodMk (entry_smooth hp hh ht)).prodMk hs)

theorem settings_smooth : ContDiff ℝ ∞ settings :=
  contDiff_const.prodMk contDiff_id

/-- The same implicit branch represents the exact itinerary at all
sufficiently close settings. The phase is strictly between the initial
and final instants of the doubled word. -/
theorem exists_marked_profile (hp : Itinerary.Path p) (hh : ∀ i, 0 < h i)
    (ht : ∀ᶠ k in 𝓝 h, Planar.Tested (returnMap k)) (hn : 0 < n)
    (hper : Function.Periodic p (n : ℤ)) :
    ∃ b : Branch (0 : Fin 2) 0, ∃ f : b.Family, ∃ S : Freq → ℝ,
      b.window ⊆ Ioi 0 ∧ ∀ᶠ k in 𝓝 h, ProfileAt p n f S k := by
  have htest := ht.self_of_nhds
  have ha := Planar.orbit_spec hp htest
  obtain ⟨φ, b, f, hφ, hb, hbt, hw, _, hf, he, _⟩ := word_conjugacy hh htest hp ha hn hper
  have hz : atPhase p h (φ.shift (entry p h)) ∈ sectionSet (1 / 2000) (1001 / 2000) 0 :=
    φ.meets.self_of_nhds
  obtain ⟨S, hS, hs⟩ := select_phases hp hh ht hz
  have hs0 : 0 < S h := by rw [hS]; exact lt_of_le_of_ne hφ.1 (phase_not_zero hp htest hz).symm
  have hs1 : S h < profilePeriod p n h := by rw [hS]; exact hφ.2
  have hq : (phaseParams p h (S h)).2 ∈ f.patch := by
    rw [hS]
    exact (show φ.map (Planar.orbit p h 0) ∈ f.patch from by rw [← he]; exact f.point_mem _ hf)
  have hT : profilePeriod p n h ∈ b.window := by
    rw [profilePeriod, entry, ← hbt]
    exact b.time_mem _ hb
  have hd := hs.self_of_nhds.1
  have hdT := (profilePeriod_smooth hp (hh 0) ht n).continuousAt
  have hdq : ContinuousAt (fun k => (phaseParams p k (S k)).2) h :=
    ((contDiff_read (0 : Fin 2) ∞).contDiffAt.comp h (atPhase_smooth hp (hh 0) ht hd)).continuousAt
  refine ⟨b, f, S, hw, ?_⟩
  filter_upwards [nearby_positive hh, ht, hs,
    settings_smooth.continuous.continuousAt.eventually (f.open_base.eventually_mem hf),
    hdq.eventually (f.open_patch.eventually_mem hq),
    hdT.eventually (b.isOpen_window.eventually_mem hT),
    hd.continuousAt.eventually (lt_mem_nhds hs0),
    hd.continuousAt.eventually_lt hdT hs1]
    with k hk htk ⟨hdS, hzk⟩ hfk hqk hwk h0k h1k
  exact profileAt_of_crossing hp hk htk hn hper hfk hqk hzk hwk ⟨h0k, h1k⟩ hdS

/-- The frequency neighbourhood is common to all periodic paths. The
smaller continuation domains of their marked profiles may differ. -/
theorem marked_profiles_near (hr : ∀ i, Table.RawBounds i (raw i)) :
    ∀ᶠ h in 𝓝 Physical.frequencies, ∀ {p : ℤ → Node} {n : ℕ},
      Itinerary.Path p → 0 < n → Function.Periodic p (n : ℤ) →
        ∃ b : Branch (0 : Fin 2) 0, ∃ f : b.Family, ∃ S : Freq → ℝ,
          b.window ⊆ Ioi 0 ∧ ∀ᶠ k in 𝓝 h, ProfileAt p n f S k := by
  filter_upwards [(Planar.transfer hr).eventually_nhds] with h ht
  intro p n hp hn hper
  exact exists_marked_profile hp ht.self_of_nhds.2.2 (ht.mono fun _ htest => htest.1) hn hper

end Kirchhoff.Nearby
