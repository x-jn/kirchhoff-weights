module

public import Kirchhoff.Dynamics.MarkedProfiles
public import Kirchhoff.Dynamics.SignedPhase

@[expose] public section

/-!
# Marked periodic profiles after arbitrary modal sign choices

A reflection can reverse the velocity at a previously selected zero.
The new mark is selected on the reflected trajectory. Both low-mode
orientations therefore use a genuine positive-velocity crossing.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Kirchhoff.Nearby

open Certificate Certificate.Symbolic Itinerary Modal.Mark

/-- A marked family on a prescribed reflected physical trajectory. -/
structure SignedProfileAt (e : Fin 2 → ℝ) (p : ℤ → Node) (n : ℕ)
    {b : Branch (0 : Fin 2) 0} (f : b.Family) (S : Freq → ℝ) (h : Freq) : Prop where
  base : settings h ∈ f.base
  phase : S h ∈ Ioo 0 (profilePeriod p n h)
  smooth : ContDiffAt ℝ ∞ S h
  start_eq : start (settings h, f.point (settings h)) =
    Modal.reflectPairs e (atPhase p h (S h))
  period : b.time (settings h, f.point (settings h)) = profilePeriod p n h
  saddle : Hyperbolic.Saddle (markedLinear b h (f.point (settings h)))

variable {e : Fin 2 → ℝ} {h : Freq} {p : ℤ → Node} {n : ℕ} {s : ℝ}
  {b : Branch (0 : Fin 2) 0}

namespace SignedProfileAt

/-- A reflected mark, represented in the same coordinates as every other
mark on the energy section. -/
def params (e : Fin 2 → ℝ) (p : ℤ → Node) (h : Freq) (s : ℝ) : Params (0 : Fin 2) :=
  (settings h, read 0 (Modal.reflectPairs e (atPhase p h s)))

theorem zero_of_reflected (he : ∀ i, e i ^ 2 = 1)
    (hx : (Modal.reflectPairs e (atPhase p h s)).1 0 = 0) :
    x ((h, entry p h), s) = 0 := by
  have hn : e 0 ≠ 0 := fun h0 => by simpa [h0] using he 0
  exact (mul_eq_zero.mp hx).resolve_left hn

theorem reflected_mem (he : ∀ i, e i ^ 2 = 1)
    (hp : Itinerary.Path p) (ht : Planar.Tested (returnMap h))
    (hx : x ((h, entry p h), s) = 0)
    (hv : 0 < e 0 * Nearby.p ((h, entry p h), s)) :
    Modal.reflectPairs e (atPhase p h s) ∈ sectionSet (1 / 2000) (1001 / 2000) 0 :=
  ⟨mul_eq_zero_of_right _ hx, hv, (Modal.energy_reflect he _ _).trans
    (energy h (z := entry p h) (entry_inBox hp ht) s)⟩

theorem exists_crossing (he : ∀ i, e i ^ 2 = 1) (hp : Itinerary.Path p)
    (hh : 0 < h 0) (ht : Planar.Tested (returnMap h)) (hn : 0 < n)
    (hper : Function.Periodic p (n : ℤ)) :
    ∃ s ∈ Ioo 0 (profilePeriod p n h), Modal.reflectPairs e (atPhase p h s) ∈
      sectionSet (1 / 2000) (1001 / 2000) 0 := by
  let u := Modal.reflectPairs e (atPhase p h 0)
  have hT : Modal.flow (1 / 2000) h u (profilePeriod p n h) = u := by
    simp only [u, Modal.flow_reflect he, profilePeriod_returns hp hh ht hper]
  have hx0 : u.1 0 ≠ 0 := by
    intro hx
    have h0 := zero_of_reflected he hx
    rw [x_zero] at h0
    exact (entry_inBox hp ht).x_pos.ne' h0
  obtain ⟨s, hs, hx, hv⟩ := Modal.exists_mark_of_period
    (by norm_num : (0 : ℝ) < 1 / 2000) hh (profilePeriod_pos hp hh ht hn)
    hT (fun h0 => hx0 h0.1)
  have heq : Modal.flow (1 / 2000) h u s = Modal.reflectPairs e (atPhase p h s) := by
    simp only [u, atPhase, Modal.flow_reflect he, G_zero]
    rfl
  rw [heq] at hx hv
  have hs0 : 0 ≠ s := by rintro rfl; exact hx0 hx
  exact ⟨s, ⟨lt_of_le_of_ne hs.1 hs0, hs.2⟩,
    reflected_mem he hp ht (zero_of_reflected he hx) hv⟩

theorem monodromy (he : ∀ i, e i ^ 2 = 1) (hp : Itinerary.Path p) (hh : ∀ i, 0 < h i)
    (ht : Planar.Tested (returnMap h)) (hn : 0 < n) (hper : Function.Periodic p (n : ℤ))
    (hz : Modal.reflectPairs e (atPhase p h s) ∈ sectionSet (1 / 2000) (1001 / 2000) 0)
    (hb : params e p h s ∈ b.source) (hT : b.time (params e p h s) = profilePeriod p n h) :
    Hyperbolic.Saddle (markedLinear b h (params e p h s).2) ∧
      ∀ u, fderiv ℝ (b.flight (settings h)) (params e p h s).2 u = u → u = 0 := by
  have ha := Planar.orbit_spec hp ht
  have hpa := ht.periodic hp ha hper
  have hdom : entry p h ∈ Physical.domain := (entry_inBox hp ht).x_pos
  obtain ⟨φ, hφ⟩ := SignedPhase.exists_at he (hh 0) hdom (T := s)
    (zero_of_reflected he hz.1) hz.2.1
  have hq : params e p h s = φ.param (entry p h) := by rw [← hφ]; rfl
  rw [hq] at hb hT ⊢
  rw [profilePeriod_eq hp ht hper] at hT
  obtain ⟨hd, hτ⟩ := doubled_smooth (hh 0) ha hpa
  have hflow : ∀ᶠ y in 𝓝 (entry p h), G ((h, y), doubledTime h p n y) =
      Physical.initial (doubledMap h p n y) :=
    (Physical.domain_open.eventually_mem hdom).mono fun _ hy => doubled_endpoint (hh 0) hy p n
  have hD := φ.conjugate_derivative hdom (hd.differentiableAt (by simp))
    hτ.continuousAt (doubledMap_fixed ha hpa) hflow hb hT
  have hs := doubled_saddle hh ht hp ha hn hper
  exact ⟨SignedPhase.marked_saddle_of_conjugacy hs
      (φ.isInvertible_map (hh 0) hdom) hD,
    φ.transfer_kernel (hh 0) hdom hD
      (trivial_saddle_kernel (doubled_area hh ha hpa) hs)⟩

theorem arc_period (he : ∀ i, e i ^ 2 = 1) (hp : Itinerary.Path p) (hh : 0 < h 0)
    (ht : Planar.Tested (returnMap h)) (hper : Function.Periodic p (n : ℤ))
    (hz : Modal.reflectPairs e (atPhase p h s) ∈ sectionSet (1 / 2000) (1001 / 2000) 0) :
    arc (params e p h s) (profilePeriod p n h) = Modal.reflectPairs e (atPhase p h s) := by
  have heq : start (params e p h s) = Modal.reflectPairs e (atPhase p h s) := lift_read hz
  rw [arc, heq, Modal.flow_reflect he]
  exact congrArg (Modal.reflectPairs e) (profilePeriod_returns hp hh ht hper s)

theorem branch_family (he : ∀ i, e i ^ 2 = 1) (hp : Itinerary.Path p)
    (hh : ∀ i, 0 < h i) (ht : Planar.Tested (returnMap h)) (hn : 0 < n)
    (hper : Function.Periodic p (n : ℤ))
    (hz : Modal.reflectPairs e (atPhase p h s) ∈ sectionSet (1 / 2000) (1001 / 2000) 0) :
    ∃ b : Branch (0 : Fin 2) 0, ∃ f : b.Family, settings h ∈ f.base ∧
      (params e p h s).2 ∈ f.patch ∧ b.window ⊆ Ioi 0 ∧ profilePeriod p n h ∈ b.window := by
  have hq : params e p h s ∈ admissible 0 := by
    change read 0 (Modal.reflectPairs e (atPhase p h s)) ∈ domain (1 / 2000) (1001 / 2000) 0
    exact read_mem_domain hz
  have ha := arc_period he hp (hh 0) ht hper hz
  obtain ⟨b, hb, hT, hw⟩ := exists_branch hq (k := 0) (hh 0)
    (t := profilePeriod p n h) (by rw [ha]; exact hz.1) (by rw [ha]; exact hz.2.1)
    (Ioi_mem_nhds (profilePeriod_pos hp (hh 0) ht hn))
  have hfix : b.map (params e p h s) = (params e p h s).2 := by
    unfold Branch.map Branch.hit
    rw [hT, ha]
    rfl
  have hker := (monodromy he hp hh ht hn hper hz hb hT).2
  obtain ⟨f, hf, hpatch, _⟩ := Branch.exists_family hb hfix hker
  exact ⟨b, f, hf, hpatch, hw, hT ▸ b.time_mem _ hb⟩

/-- The phase selector varies with the active frequencies. Its orientation
is tested after reflection. -/
theorem select_shift (he : ∀ i, e i ^ 2 = 1) (hp : Itinerary.Path p)
    (hh : ∀ i, 0 < h i) (ht : ∀ᶠ k in 𝓝 h, Planar.Tested (returnMap k))
    (hz : Modal.reflectPairs e (atPhase p h s) ∈ sectionSet (1 / 2000) (1001 / 2000) 0) :
    ∃ S : Freq → ℝ, S h = s ∧ ∀ᶠ k in 𝓝 h, ContDiffAt ℝ ∞ S k ∧
      Modal.reflectPairs e (atPhase p k (S k)) ∈ sectionSet (1 / 2000) (1001 / 2000) 0 := by
  let X := fun w : Freq × ℝ => x ((w.1, entry p w.1), w.2)
  let V := fun w : Freq × ℝ => e 0 * Nearby.p ((w.1, entry p w.1), w.2)
  have hD (k : Freq) (t : ℝ) (hk : 0 < k 0)
      (htk : ∀ᶠ r in 𝓝 k, Planar.Tested (returnMap r)) :
      ContDiffAt ℝ ∞ X (k, t) ∧ ContDiffAt ℝ ∞ V (k, t) := by
    have hG : ContDiffAt ℝ ∞ (fun w : Freq × ℝ => atPhase p w.1 w.2) (k, t) := by
      have hr := G_smooth k (z := entry p k) (entry_inBox hp htk.self_of_nhds) t
      exact hr.comp (f := fun w => ((w.1, entry p w.1), w.2)) (k, t)
        ((contDiffAt_fst.prodMk ((entry_smooth hp hk htk).comp (k, t) contDiffAt_fst)).prodMk
          contDiffAt_snd)
    exact ⟨contDiffAt_pi.mp hG.fst 0, contDiffAt_const.mul (contDiffAt_pi.mp hG.snd 0)⟩
  have hroot : X (h, s) = 0 := zero_of_reflected he hz.1
  have hv : 0 < V (h, s) := hz.2.1
  obtain ⟨hX, hV⟩ := hD h s (hh 0) ht
  obtain ⟨S, hS, hs, hSX, hu⟩ := Event.exists_time hX hroot (dx (h, entry p h) s)
    (mul_ne_zero (hh 0).ne' (right_ne_zero_of_mul hv.ne'))
  have hg : Tendsto (fun k => (k, S k)) (𝓝 h) (𝓝 (h, s)) := by
    rw [← hS]
    exact tendsto_id.prodMk_nhds hs.continuousAt
  refine ⟨S, hS, ?_⟩
  filter_upwards [nearby_positive hh, ht.eventually_nhds, hSX,
    hg.eventually (hV.continuousAt.eventually (lt_mem_nhds hv)), hg.eventually hu.eventually_nhds]
    with k hk htk hx hvk huk
  refine ⟨?_, reflected_mem he hp htk.self_of_nhds hx hvk⟩
  obtain ⟨R, hR, hdR, hRX, _⟩ := Event.exists_time (hD k (S k) (hk 0) htk).1 hx
    (dx (k, entry p k) (S k)) (mul_ne_zero (hk 0).ne' (right_ne_zero_of_mul hvk.ne'))
  have hRk : Tendsto (fun j => (j, R j)) (𝓝 k) (𝓝 (k, S k)) := by
    rw [← hR]
    exact tendsto_id.prodMk_nhds hdR.continuousAt
  exact hdR.congr_of_eventuallyEq
    ((hRX.and (hRk.eventually huk)).mono fun _ h => h.2.mp h.1)

theorem of_crossing {f : b.Family} {S : Freq → ℝ}
    (he : ∀ i, e i ^ 2 = 1) (hp : Itinerary.Path p) (hh : ∀ i, 0 < h i)
    (ht : Planar.Tested (returnMap h)) (hn : 0 < n) (hper : Function.Periodic p (n : ℤ))
    (ha : settings h ∈ f.base) (hq : (params e p h (S h)).2 ∈ f.patch)
    (hz : Modal.reflectPairs e (atPhase p h (S h)) ∈ sectionSet (1 / 2000) (1001 / 2000) 0)
    (hw : profilePeriod p n h ∈ b.window)
    (hs : S h ∈ Ioo 0 (profilePeriod p n h)) (hd : ContDiffAt ℝ ∞ S h) :
    SignedProfileAt e p n f S h := by
  have hb : params e p h (S h) ∈ b.source := f.mem_source _ ha _ hq
  have harc := arc_period he hp (hh 0) ht hper hz
  have hT : b.time (params e p h (S h)) = profilePeriod p n h := by
    apply (b.unique _ hb _ hw).mp
    change (arc (params e p h (S h)) (profilePeriod p n h)).1 0 = 0
    rw [harc]
    exact hz.1
  have hfix : b.map (params e p h (S h)) = (params e p h (S h)).2 := by
    unfold Branch.map Branch.hit
    rw [hT, harc]
    rfl
  have heq : f.point (settings h) = (params e p h (S h)).2 := (f.unique _ ha _ hq).mp hfix
  refine ⟨ha, hs, hd, ?_, ?_, ?_⟩
  · rw [heq]
    exact lift_read hz
  · rw [heq]
    exact hT
  · rw [heq]
    exact (monodromy he hp hh ht hn hper hz hb hT).1

end SignedProfileAt

open SignedProfileAt

/-- A prescribed modal sign choice, including a reversed low mode, admits
one nearby family on the positive-velocity section. -/
theorem exists_signed_profile (e : Fin 2 → ℝ) (he : ∀ i, e i ^ 2 = 1)
    (hp : Itinerary.Path p) (hh : ∀ i, 0 < h i)
    (ht : ∀ᶠ k in 𝓝 h, Planar.Tested (returnMap k)) (hn : 0 < n)
    (hper : Function.Periodic p (n : ℤ)) :
    ∃ b : Branch (0 : Fin 2) 0, ∃ f : b.Family, ∃ S : Freq → ℝ,
      b.window ⊆ Ioi 0 ∧ ∀ᶠ k in 𝓝 h, SignedProfileAt e p n f S k := by
  obtain ⟨s, hs, hz⟩ := exists_crossing he hp (hh 0) ht.self_of_nhds hn hper
  obtain ⟨b, f, hf, hq, hw, hT⟩ := branch_family he hp hh ht.self_of_nhds hn hper hz
  obtain ⟨S, hS, hsel⟩ := select_shift he hp hh ht hz
  subst s
  have hd := hsel.self_of_nhds.1
  have hdT := (profilePeriod_smooth hp (hh 0) ht n).continuousAt
  have hdq : ContinuousAt (fun k => (params e p k (S k)).2) h :=
    ((contDiff_read (0 : Fin 2) ∞).contDiffAt.comp h
      ((SignedPhase.contDiff_reflect e).contDiffAt.comp h (atPhase_smooth hp (hh 0) ht hd))).continuousAt
  refine ⟨b, f, S, hw, ?_⟩
  filter_upwards [nearby_positive hh, ht, hsel,
    settings_smooth.continuous.continuousAt.eventually (f.open_base.eventually_mem hf),
    hdq.eventually (f.open_patch.eventually_mem hq),
    hdT.eventually (b.isOpen_window.eventually_mem hT),
    hd.continuousAt.eventually (lt_mem_nhds hs.1), hd.continuousAt.eventually_lt hdT hs.2]
    with k hk htk ⟨hdS, hzk⟩ hfk hqk hwk h0k h1k
  exact of_crossing he hp hk htk hn hper hfk hqk hzk hwk ⟨h0k, h1k⟩ hdS

theorem signed_profiles_near (hr : ∀ i, Table.RawBounds i (raw i)) :
    ∀ᶠ h in 𝓝 Physical.frequencies, ∀ (e : Fin 2 → ℝ) (_ : ∀ i, e i ^ 2 = 1)
      {p : ℤ → Node} {n : ℕ}, Itinerary.Path p → 0 < n → Function.Periodic p (n : ℤ) →
      ∃ b : Branch (0 : Fin 2) 0, ∃ f : b.Family, ∃ S : Freq → ℝ,
        b.window ⊆ Ioi 0 ∧ ∀ᶠ k in 𝓝 h, SignedProfileAt e p n f S k := by
  filter_upwards [(Planar.transfer hr).eventually_nhds] with h ht
  intro e he p n hp hn hper
  exact exists_signed_profile e he hp ht.self_of_nhds.2.2 (ht.mono fun _ htest => htest.1) hn hper

end Kirchhoff.Nearby
