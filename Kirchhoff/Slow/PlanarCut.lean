module

public import Kirchhoff.Slow.PlanarPeriods
public import Kirchhoff.Slow.SampledCut

@[expose] public section

/-!
# Physical planar cuts in the four-link chain

The two periodic marks and their local return branches are inputs.
Neither end is selected afresh. The phase of each is measured on the
corresponding reflected periodic motion. The common global sign choice
is arbitrary and agrees at the two cuts because both hit counts are
multiples of doubled periods.
-/

noncomputable section

open Filter Topology BoundedContinuousFunction
open scoped ContDiff

namespace Kirchhoff.Slow.Chain

open Certificate Certificate.Symbolic Itinerary Planar Cascade Modal.Mark
open Nearby (settings returnMap Marked)
open PlanarPeriods

set_option maxRecDepth 4096

variable {e : Fin 2 → ℝ} {h : Nearby.Freq} {p q : ℤ → Node} {a b z : ℤ → Plane}
    {m n : ℕ} {bL bR : Branch (0 : Fin 2) 0} {u v : Marked}

/-- Prescribed positive crossing of the signed physical cycle, with the
full physical period used by the adjoining edge. -/
structure MarkedAt (e : Fin 2 → ℝ) (h : Nearby.Freq) (a : ℤ → Plane) (m : ℕ)
    (b : Branch (0 : Fin 2) 0) (u : Marked) : Prop where
  mem : (settings h,u) ∈ b.source
  fixed : b.flight (settings h) u = u
  period : b.time (settings h,u) = fullTime h a m
  signed : ∃ t, Modal.Mark.start (settings h,u) =
    Modal.reflectPairs e (Nearby.G ((h,a 0),t))

theorem MarkedAt.of_profile (ha : Shadow (returnMap h) p a m) (ht : Tested (returnMap h))
    {f : bL.Family} {S : Nearby.Freq → ℝ} (hs : Nearby.SignedProfileAt e p m f S h) :
    MarkedAt e h a m bL (f.point (settings h)) := by
  have he : Nearby.entry p h = a 0 :=
    congrFun (orbit_eq ha.path ht ha.orbit) 0
  refine ⟨f.source hs.base, f.fixed hs.base, ?_, S h, ?_⟩
  · rw [hs.period, Nearby.profilePeriod_eq ha.path ht ha.code, he, ha.doubled_duration]
  · rw [hs.start_eq, Nearby.atPhase, he]

theorem phase_map {w : Plane} (φ : Nearby.SignedPhase e h w) :
    land (settings h) (embedding e) φ.shift 0 = φ.map := by
  funext y
  rw [land, embedding, Modal.flow_reflect φ.signs]
  rfl

theorem phase_landing {w : Plane} (hz : w ∈ Physical.domain)
    (φ : Nearby.SignedPhase e h w) :
    Landing (settings h) (embedding e) φ.shift 0 w := by
  refine Landing.of_smooth
    ((Nearby.SignedPhase.contDiff_reflect e).contDiffAt.comp _ (Physical.initial_smooth hz))
    φ.smooth ?_
  filter_upwards [φ.meets] with y hy
  rw [embedding, Modal.flow_reflect φ.signs]
  exact hy

theorem phase_given {w : Plane} {t : ℝ} (he : ∀ i, e i ^ 2 = 1)
    (hh : 0 < h 0) (hz : w ∈ Physical.domain)
    (hs : Modal.reflectPairs e (Nearby.G ((h,w),t)) ∈ sectionSet (1/2000) (1001/2000) 0) :
    ∃ φ : Nearby.SignedPhase e h w,
      φ.map w = read 0 (Modal.reflectPairs e (Nearby.G ((h,w),t))) := by
  have hx : Nearby.x ((h,w),t) = 0 := by
    have hn : e 0 ≠ 0 := fun e0 => by simpa [e0] using he 0
    have hxe : e 0 * Nearby.x ((h,w),t) = 0 := hs.1
    exact (mul_eq_zero.mp hxe).resolve_left hn
  have hv : 0 < e 0 * Nearby.p ((h,w),t) := hs.2.1
  obtain ⟨φ, hφ⟩ := Nearby.SignedPhase.exists_at (T := t) (z := w) he hh hz hx hv
  exact ⟨φ, congrArg (fun s => read (0 : Fin 2)
    (Modal.reflectPairs e (Nearby.G ((h,w),s)))) hφ⟩

theorem MarkedAt.phase (hu : MarkedAt e h a m bL u) (he : ∀ i, e i ^ 2 = 1)
    (hh : 0 < h 0) (ha : Shadow (returnMap h) p a m) :
    ∃ φ : Nearby.SignedPhase e h (a 0), φ.map (a 0) = u := by
  obtain ⟨t, ht⟩ := hu.signed
  have hz : a 0 ∈ Physical.domain := (ha.orbit.inBox 0).x_pos
  have hu' := bL.valid hu.mem
  change u ∈ domain (1/2000) (1001/2000) (0 : Fin 2) at hu'
  have hs : Modal.Mark.start (settings h,u) ∈ sectionSet (1/2000) (1001/2000) 0 :=
    lift_mem_section (q := u) hu'
  have ht' := congrArg (read (0 : Fin 2)) ht
  have hr : read (0 : Fin 2) (Modal.Mark.start (settings h,u)) = u :=
    read_lift (1/2000) (1001/2000) (0 : Fin 2) u
  rw [ht] at hs
  obtain ⟨φ,hφ⟩ := phase_given (t := t) he hh hz hs
  exact ⟨φ,hφ.trans (ht'.symm.trans hr)⟩

theorem MarkedAt.endpoint (hu : MarkedAt e h a m bL u) (he : ∀ i, e i ^ 2 = 1)
    (hh : 0 < h 0) (ha : Shadow (returnMap h) p a m) :
    ∃ φ : Plane → ℝ, TailCuts.Endpoint (settings h) (embedding e) φ (a 0) bL ∧
      land (settings h) (embedding e) φ 0 (a 0) = u := by
  obtain ⟨φ, hφ⟩ := hu.phase he hh ha
  have hz : a 0 ∈ Physical.domain := (ha.orbit.inBox 0).x_pos
  have heq := (congrFun (phase_map φ) (a 0)).trans hφ
  refine ⟨φ.shift, ⟨phase_landing hz φ, ?_, ?_, ?_, ?_⟩, heq⟩
  · rw [phase_map φ]
    exact φ.isInvertible_map hh hz
  · rw [heq]
    exact hu.mem
  · rw [heq, hu.period]
    exact (ha.physical hh).1
  · rw [heq]
    exact hu.fixed

/-- Transfer of the actual planar inverse to marks with prescribed phases. -/
theorem cut_of_marks (hh : Ready h) (he : ∀ i, e i ^ 2 = 1)
    (ha : Shadow (returnMap h) p a m) (hb : Shadow (returnMap h) q b n)
    (hp : Itinerary.Path (splice p q)) (hz : SectionOrbit (returnMap h) (splice p q) z)
    (hL : Tendsto (fun i => z i - a i) atBot (𝓝 0))
    (hR : Tendsto (fun i => z i - b i) atTop (𝓝 0))
    (hl : MarkedAt e h a m bL u) (hr : MarkedAt e h b n bR v) :
    ∃ fly : Branch (0 : Fin 2) 0, ∃ x : ℤ →ᵇ Marked,
      (Cut.mk bL fly bR (.refl ℝ _)).Nominal (settings h) x u v := by
  obtain ⟨φ, hφ, hu⟩ := hl.endpoint he (hh.positive 0) ha
  obtain ⟨ψ, hψ, hv⟩ := hr.endpoint he (hh.positive 0) hb
  have hs := left_limit ha hL
  have ht := right_limit hb hR
  have hleft := left_period (hh.positive 0) ha hz hs
  have hright := right_period (hh.positive 0) hb hz ht
  rw [← hl.period, ← hu] at hleft
  rw [← hr.period, ← hv] at hright

  obtain ⟨R, hR'⟩ := derivative_bound (hh.positive 0)
  have hg := signed_hits he (hh.positive 0) hh.tested hp hz
  rw [← hu, ← hv]
  exact (grid ha.pos hb.pos).nominal
    (X := charts e (splice p q)) (y := z) (τ := fun _ => Nearby.time h)
    (F := fun i => returnMap h (splice p q i)) hs ht
    (charts_left e ha.code q) (charts_right e hb.code p) hφ hψ
    (fun i => (Nearby.time_spec (hh.positive 0) (hz.inBox i)).1) hleft hright hg
    (hh.tested.differentiableAt hp hz) (hh.tested.unweighted hp hz)
    (fun i => hR' _ _ (hz.inBox i)) (hh.positive 0) (.refl ℝ _)

theorem MarkedAt.of_state (hh : 0 < h 0) (he : ∀ i, e i ^ 2 = 1)
    (ha : Shadow (returnMap h) p a m)
    {μ : Modal.State (Fin 2)} {t : ℝ}
    (hm : μ ∈ sectionSet (1/2000) (1001/2000) 0)
    (heq : μ = Modal.reflectPairs e (FlightTails.path h (a 0) t)) :
    ∃ B, MarkedAt e h a m B (read 0 μ) := by
  let d : Params (0 : Fin 2) := (settings h, read 0 μ)
  have hd : d ∈ admissible (0 : Fin 2) := by
    change read (0 : Fin 2) μ ∈ domain (1/2000) (1001/2000) (0 : Fin 2)
    exact read_mem_domain hm
  have hs : Modal.Mark.start d = μ := by
    change lift (1/2000) (1001/2000) (0 : Fin 2) (read 0 μ) = μ
    exact lift_read hm
  obtain ⟨hT,hper⟩ := ha.physical hh
  have ha' : arc d (fullTime h a m) = μ := by
    change Modal.flow (1/2000) h (Modal.Mark.start d) (fullTime h a m) = μ
    rw [hs, heq, Modal.flow_reflect he]
    change Modal.reflectPairs e
      (Modal.flow (1/2000) h (Modal.flow (1/2000) h (Physical.initial (a 0)) t)
        (fullTime h a m)) = _
    rw [← Modal.flow_add, hper t]
    rfl
  obtain ⟨B,hB,ht,_⟩ := exists_branch (p := d) (k := 0) (t := fullTime h a m) hd hh
    (by rw [ha']; exact hm.1) (by rw [ha']; exact hm.2.1) (Ioi_mem_nhds hT)
  refine ⟨B, hB, ?_, ht, t, hs.trans heq⟩
  change read 0 (arc d (B.time d)) = read 0 μ
  rw [ht, ha']

namespace Pattern

variable {w : AllRows} {ε : ℝ} {j : Letter} {x : Transverse.Path}

theorem Joined.nominal (hj : Joined w ε j h a x b) (hh : Ready h) (he : ∀ i, e i ^ 2 = 1)
    (hl : MarkedAt e h a (cycle j (highCount w ε j) (lowCount w ε j)) bL u)
    (hr : MarkedAt e h b (high j).hits bR v) :
    ∃ fly : Branch (0 : Fin 2) 0, ∃ y : ℤ →ᵇ Marked,
      (Cut.mk bL fly bR (.refl ℝ _)).Nominal (settings h) y u v :=
  cut_of_marks hh he hj.link.past hj.link.future (path_planar _ _ _)
    hj.link.orbit hj.arcs.left_limit hj.arcs.right_limit hl hr

/-- Physical planar cuts at two already selected signed endpoint states. -/
theorem Joined.nominal_at_marks_frame (hj : Joined w ε j h a x b) (hh : Ready h)
    (he : ∀ i, e i ^ 2 = 1) {μ ν : Modal.State (Fin 2)} {t₁ t₂ : ℝ}
    (hm : μ ∈ sectionSet (1/2000) (1001/2000) 0)
    (hn : ν ∈ sectionSet (1/2000) (1001/2000) 0)
    (hμ : μ = Modal.reflectPairs e (FlightTails.path h (a 0) t₁))
    (hν : ν = Modal.reflectPairs e (FlightTails.path h (b 0) t₂)) :
    ∃ B : Cut (0 : Fin 2) 0, ∃ y : ℤ →ᵇ Marked, ∃ l u : Marked,
      B.Nominal (settings h) y l u ∧
      Modal.Mark.start (settings h,l) = μ ∧
      Modal.Mark.start (B.target (settings h,u)) = ν ∧
      B.time 0 (settings h,l) =
        fullTime h a (cycle j (highCount w ε j) (lowCount w ε j)) ∧
      B.time 2 (settings h,u) = fullTime h b (high j).hits ∧
      B.frame = .refl ℝ _ := by
  obtain ⟨L, hL⟩ := MarkedAt.of_state (hh.positive 0) he hj.link.past hm hμ
  obtain ⟨R, hR⟩ := MarkedAt.of_state (hh.positive 0) he hj.link.future hn hν
  obtain ⟨fly, y, hy⟩ := hj.nominal hh he hL hR
  refine ⟨Cut.mk L fly R (.refl ℝ _), y, read 0 μ, read 0 ν, hy, ?_, ?_, hL.period, hR.period, rfl⟩
  · change lift (1/2000) (1001/2000) (0 : Fin 2) (read 0 μ) = μ
    exact lift_read hm
  · change lift (1/2000) (1001/2000) (0 : Fin 2) (read 0 ν) = ν
    exact lift_read hn

theorem Joined.nominal_at_marks (hj : Joined w ε j h a x b) (hh : Ready h)
    (he : ∀ i, e i ^ 2 = 1) {μ ν : Modal.State (Fin 2)} {t₁ t₂ : ℝ}
    (hm : μ ∈ sectionSet (1/2000) (1001/2000) 0)
    (hn : ν ∈ sectionSet (1/2000) (1001/2000) 0)
    (hμ : μ = Modal.reflectPairs e (FlightTails.path h (a 0) t₁))
    (hν : ν = Modal.reflectPairs e (FlightTails.path h (b 0) t₂)) :
    ∃ B : Cut (0 : Fin 2) 0, ∃ y : ℤ →ᵇ Marked, ∃ l u : Marked,
      B.Nominal (settings h) y l u ∧
      Modal.Mark.start (settings h,l) = μ ∧
      Modal.Mark.start (B.target (settings h,u)) = ν ∧
      B.time 0 (settings h,l) =
        fullTime h a (cycle j (highCount w ε j) (lowCount w ε j)) ∧
      B.time 2 (settings h,u) = fullTime h b (high j).hits := by
  obtain ⟨B, y, l, r, hy, h₁, h₂, hL, hR, _⟩ :=
    hj.nominal_at_marks_frame hh he hm hn hμ hν
  exact ⟨B, y, l, r, hy, h₁, h₂, hL, hR⟩

end Pattern

end Kirchhoff.Slow.Chain
