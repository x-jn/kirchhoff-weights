module

public import Kirchhoff.Dynamics.MarkPersistence
public import Kirchhoff.Dynamics.Nearby
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Changing the marked phase of the two-mode orbit

The finite certificate uses a zero of the low velocity, with positive
low displacement. The cascade uses a zero of the low displacement,
with positive low velocity. The change of coordinates is a local smooth
flight. Its differential is invertible by the reverse crossing. For a
full physical period the two section maps are locally conjugate.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Kirchhoff.Nearby

open Certificate Modal.Mark

/-- Two-dimensional section at a positive-velocity zero of the low mode. -/
abbrev Marked := Coords (0 : Fin 2)

/-- Physical settings of the finite certificate, at variable frequencies. -/
def settings (h : Freq) : Settings (Fin 2) := ((1 / 2000, 1001 / 2000), h)

/-- There is one remaining modal pair on the marked section. -/
def markedPair : Point ≃ₗ[ℝ] Marked where
  toFun z := fun _ => z
  invFun q := q ⟨1, by decide⟩
  left_inv _ := rfl
  right_inv q := by
    funext i
    apply congrArg q
    apply Subtype.ext
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact (hi rfl).elim
    · rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {h : Freq} {z : Point} {T : ℝ}

/-- A smooth phase shift meeting the indicated positive section. -/
structure Phase (h : Freq) (z : Point) where
  shift : Point → ℝ
  smooth : ContDiffAt ℝ ∞ shift z
  meets : ∀ᶠ w in 𝓝 z, G ((h, w), shift w) ∈ sectionSet (1 / 2000) (1001 / 2000) 0

theorem phase_path_smooth (h : Freq) (hz : z ∈ Physical.domain) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun w : Point × ℝ => G ((h, w.1), w.2)) (z, t) := by
  let g := fun w : Point × ℝ => (Physical.initial w.1, w.2)
  have hg : ContDiffAt ℝ ∞ g (z, t) :=
    ((Physical.initial_smooth hz).comp (z, t) contDiffAt_fst).prodMk contDiffAt_snd
  exact (Modal.contDiff_flow_state_time (1 / 2000) h).contDiffAt.comp (z, t) hg

theorem exists_phase_at (hh : 0 < h 0) (hz : z ∈ Physical.domain)
    (hx : x ((h, z), T) = 0) (hv : 0 < p ((h, z), T)) :
    ∃ φ : Phase h z, φ.shift z = T := by
  have hg := phase_path_smooth h hz T
  have hd : ContDiffAt ℝ ∞ (fun w : Point × ℝ => x ((h, w.1), w.2)) (z, T) :=
    contDiffAt_pi.mp hg.fst 0
  obtain ⟨τ, hτ, hs, he, _⟩ := Event.exists_time hd hx (dx (h, z) T) (mul_pos hh hv).ne'
  refine ⟨⟨τ, hs, ?_⟩, hτ⟩
  have hpin : Tendsto (fun w => (w, τ w)) (𝓝 z) (𝓝 (z, T)) := by
    rw [← hτ]
    exact tendsto_id.prodMk_nhds hs.continuousAt
  have hp : ContinuousAt (fun w : Point × ℝ => p ((h, w.1), w.2)) (z, T) :=
    (contDiffAt_pi.mp hg.snd 0).continuousAt
  filter_upwards [Physical.domain_open.mem_nhds hz, he,
    hpin.eventually (hp.eventually (lt_mem_nhds hv))] with w hw hxw hvw
  exact ⟨hxw, hvw, (Modal.energy_flow (1 / 2000) h (Physical.initial w) (τ w)).trans
    (Physical.initial_energy_of_pos (z := w) hw)⟩

theorem exists_phase (hh : 0 < h 0) (hz : z ∈ Physical.domain) (ht : 0 < T)
    (hreturn : G ((h, z), T) = Physical.initial z) :
    ∃ φ : Phase h z, φ.shift z ∈ Ico 0 T := by
  have hne : ¬ ((Physical.initial z).1 0 = 0 ∧ (Physical.initial z).2 0 = 0) :=
    fun h0 => (show 0 < Section.x z.1 z.2 from hz).ne' h0.1
  obtain ⟨s, hs, hx, hv⟩ := Modal.exists_mark_of_period
    (by norm_num : (0 : ℝ) < 1 / 2000) hh ht hreturn hne
  obtain ⟨φ, hφ⟩ := exists_phase_at (T := s) hh hz hx hv
  exact ⟨φ, by rw [hφ]; exact hs⟩

namespace Phase

variable (φ : Phase h z)

/-- The independent coordinates of the new mark. -/
def map (w : Point) : Marked := read 0 (G ((h, w), φ.shift w))

def param (w : Point) : Params (0 : Fin 2) := (settings h, φ.map w)

theorem adm : φ.param z ∈ admissible 0 := by
  change read 0 (G ((h, z), φ.shift z)) ∈ domain (1 / 2000) (1001 / 2000) 0
  exact read_mem_domain φ.meets.self_of_nhds

theorem start_eq : ∀ᶠ w in 𝓝 z, start (φ.param w) = G ((h, w), φ.shift w) :=
  φ.meets.mono fun _ hw => lift_read hw

theorem contDiffAt_map (hz : z ∈ Physical.domain) : ContDiffAt ℝ ∞ φ.map z := by
  have hb : ContDiffAt ℝ ∞ (fun w => G ((h, w), φ.shift w)) z :=
    ContDiffAt.comp₂ (g := fun w : Point × ℝ => G ((h, w.1), w.2))
      (f₁ := id) (f₂ := φ.shift) (phase_path_smooth h hz (φ.shift z))
      contDiffAt_id φ.smooth
  exact (contDiff_read (0 : Fin 2) ∞).contDiffAt.comp z hb

theorem contDiffAt_param (hz : z ∈ Physical.domain) : ContDiffAt ℝ ∞ φ.param z :=
  contDiffAt_const.prodMk (φ.contDiffAt_map hz)

theorem arc_eq : ∀ᶠ w in 𝓝 z, ∀ s, arc (φ.param w) s = G ((h, w), φ.shift w + s) := by
  filter_upwards [φ.start_eq] with w hw s
  unfold arc
  rw [hw]
  exact (Modal.flow_add (1 / 2000) h (Physical.initial w) (φ.shift w) s).symm

theorem back_eq :
    ∀ᶠ w in 𝓝 z, arc (φ.param w) (-φ.shift w) = Physical.initial w := by
  filter_upwards [φ.arc_eq] with w hw
  rw [hw, add_neg_cancel, G_zero]

/-- Reverse the local section change by solving the low-velocity
event in negative time. -/
theorem exists_left_inverse (hh : 0 < h 0) (hz : z ∈ Physical.domain) :
    ∃ ψ : Marked → Point, ContDiffAt ℝ ∞ ψ (φ.map z) ∧ ψ ∘ φ.map =ᶠ[𝓝 z] id := by
  let q := φ.map z
  let t := -φ.shift z
  let A := fun w : Marked × ℝ => arc (settings h, w.1) w.2
  let v := fun w : Marked × ℝ => (A w).2 0
  have hA : ContDiffAt ℝ ∞ A (q, t) := by
    have hg : ContDiffAt ℝ ∞ (fun w : Marked × ℝ =>
        ((settings h, w.1), w.2)) (q, t) :=
      (contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd
    exact (contDiffAt_arc φ.adm t).comp (f := fun w : Marked × ℝ =>
      ((settings h, w.1), w.2)) (q, t) hg
  have hAz : A (q, t) = Physical.initial z := φ.back_eq.self_of_nhds
  have hvc : ContDiffAt ℝ ∞ v (q, t) := contDiffAt_pi.mp hA.snd 0
  have hv0 : v (q, t) = 0 := by rw [show v (q, t) = (A (q, t)).2 0 from rfl, hAz]; rfl
  have hd : HasDerivAt (fun s => v (q, s))
      (-h 0 * Modal.coeff (1 / 2000) (A (q, t)) * (A (q, t)).1 0) t :=
    (Modal.hasDerivAt_field_iff.mp
      (Modal.hasDerivAt_flow (1 / 2000) h (start (φ.param z)) t)).2 0
  have hx : 0 < (A (q, t)).1 0 := by rw [hAz]; exact hz
  have hc : 0 < Modal.coeff (1 / 2000) (A (q, t)) :=
    add_pos_of_pos_of_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨σ, hσ, hs, _, hu⟩ := Event.exists_time hvc hv0 hd
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hh.ne') hc.ne') hx.ne')
  let ψ := fun y => Modal.highPair (A (y, σ y))
  refine ⟨ψ, ?_, ?_⟩
  · have hD : ContDiffAt ℝ ∞ (fun y => A (y, σ y)) q := by
      refine ContDiffAt.comp₂ (g := A) (f₁ := id) (f₂ := σ) ?_ contDiffAt_id hs
      rw [hσ]
      exact hA
    exact (contDiffAt_pi.mp hD.fst 1).prodMk (contDiffAt_pi.mp hD.snd 1)
  · have ht : Tendsto (fun w => (φ.map w, -φ.shift w)) (𝓝 z) (𝓝 (q, t)) :=
      (φ.contDiffAt_map hz).continuousAt.tendsto.prodMk_nhds φ.smooth.continuousAt.neg.tendsto
    filter_upwards [ht.eventually hu, φ.back_eq] with w hw hw'
    have hh' : A (φ.map w, -φ.shift w) = Physical.initial w := hw'
    have eq : σ (φ.map w) = -φ.shift w := hw.mp (by
      change (A (φ.map w, -φ.shift w)).2 0 = 0
      rw [hh']
      rfl)
    change Modal.highPair (A (φ.map w, σ (φ.map w))) = w
    rw [eq, hh']
    rfl

theorem isInvertible_map (hh : 0 < h 0) (hz : z ∈ Physical.domain) :
    (fderiv ℝ φ.map z).IsInvertible := by
  obtain ⟨ψ, hd, he⟩ := φ.exists_left_inverse hh hz
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z (hd.differentiableAt (by simp))
    ((φ.contDiffAt_map hz).differentiableAt (by simp)), fderiv_id] at h
  have hinv : Function.LeftInverse (fderiv ℝ ψ (φ.map z)) (fderiv ℝ φ.map z) :=
    fun u => DFunLike.congr_fun h u
  exact ⟨((fderiv ℝ φ.map z).toLinearMap.linearEquivOfInjective
    hinv.injective markedPair.finrank_eq).toContinuousLinearEquiv, rfl⟩

variable {R : Point → Point} {τ : Point → ℝ}
  {b : Branch (0 : Fin 2) 0}

/-- An entire physical return changes its travel time by the displacement
between the outgoing and incoming phase shifts. No extra half-return
or sign convention is inserted. -/
theorem return_in_window (hz : z ∈ Physical.domain) (hR : ContinuousAt R z)
    (hτ : ContinuousAt τ z) (hfix : R z = z)
    (hflow : ∀ᶠ y in 𝓝 z, G ((h, y), τ y) = Physical.initial (R y))
    (hp : φ.param z ∈ b.source) (ht : b.time (φ.param z) = τ z) :
    ∀ᶠ y in 𝓝 z, b.time (φ.param y) = τ y + φ.shift (R y) - φ.shift y ∧
      b.flight (settings h) (φ.map y) = φ.map (R y) := by
  let t := fun y => τ y + φ.shift (R y) - φ.shift y
  have hsc : ContinuousAt φ.shift (R z) := by rw [hfix]; exact φ.smooth.continuousAt
  have htc : ContinuousAt t z :=
    (hτ.add (hsc.comp hR)).sub φ.smooth.continuousAt
  have htz : t z ∈ b.window := by
    simp only [t, hfix, add_sub_cancel_right, ← ht]
    exact b.time_mem _ hp
  have hR' : Tendsto R (𝓝 z) (𝓝 z) := by simpa only [hfix] using hR.tendsto
  filter_upwards [(φ.contDiffAt_param hz).continuousAt.eventually
    (b.isOpen_source.eventually_mem hp), htc.eventually (b.isOpen_window.eventually_mem htz),
    hR'.eventually φ.meets, hflow, φ.arc_eq] with y hy hyt hRy hf ha
  have hhit : arc (φ.param y) (t y) = G ((h, R y), φ.shift (R y)) := by
    rw [ha, show φ.shift y + t y = τ y + φ.shift (R y) from by dsimp [t]; ring]
    change Modal.flow (1 / 2000) h (Physical.initial y) (τ y + φ.shift (R y)) = _
    rw [Modal.flow_add]
    change Modal.flow (1 / 2000) h (G ((h, y), τ y)) (φ.shift (R y)) = _
    rw [hf]
    rfl
  have heq : b.time (φ.param y) = t y := by
    apply (b.unique _ hy _ hyt).mp
    change (arc (φ.param y) (t y)).1 0 = 0
    rw [hhit]
    exact hRy.1
  refine ⟨heq, ?_⟩
  change read 0 (arc (φ.param y) (b.time (φ.param y))) = φ.map (R y)
  rw [heq, hhit]
  rfl

theorem conjugates (hz : z ∈ Physical.domain) (hR : ContinuousAt R z)
    (hτ : ContinuousAt τ z) (hfix : R z = z)
    (hflow : ∀ᶠ y in 𝓝 z, G ((h, y), τ y) = Physical.initial (R y))
    (hp : φ.param z ∈ b.source) (ht : b.time (φ.param z) = τ z) :
    b.flight (settings h) ∘ φ.map =ᶠ[𝓝 z] φ.map ∘ R :=
  (φ.return_in_window hz hR hτ hfix hflow hp ht).mono fun _ hy => hy.2

/-- Exact conjugacy of the true derivatives, including the displacement
of the target crossing. -/
theorem conjugate_derivative (hz : z ∈ Physical.domain) (hd : DifferentiableAt ℝ R z)
    (hτ : ContinuousAt τ z) (hfix : R z = z)
    (hflow : ∀ᶠ y in 𝓝 z, G ((h, y), τ y) = Physical.initial (R y))
    (hp : φ.param z ∈ b.source) (ht : b.time (φ.param z) = τ z) :
    fderiv ℝ (b.flight (settings h)) (φ.map z) ∘L fderiv ℝ φ.map z =
      fderiv ℝ φ.map z ∘L fderiv ℝ R z := by
  have he := (φ.conjugates hz hd.continuousAt hτ hfix hflow hp ht).fderiv_eq (𝕜 := ℝ)
  have hQ := (φ.contDiffAt_map hz).differentiableAt (by simp)
  have hQ' : DifferentiableAt ℝ φ.map (R z) := by rw [hfix]; exact hQ
  have hF : DifferentiableAt ℝ (b.flight (settings h)) (φ.map z) :=
    (b.contDiffAt_flight hp).differentiableAt (by simp)
  rw [fderiv_comp z hF hQ, fderiv_comp z hQ' hd, hfix] at he
  exact he

theorem transfer_kernel (hh : 0 < h 0) (hz : z ∈ Physical.domain)
    (hD : fderiv ℝ (b.flight (settings h)) (φ.map z) ∘L fderiv ℝ φ.map z =
      fderiv ℝ φ.map z ∘L fderiv ℝ R z)
    (hker : ∀ u, fderiv ℝ R z u = u → u = 0) :
    ∀ u, fderiv ℝ (b.flight (settings h)) (φ.map z) u = u → u = 0 := by
  intro u hu
  obtain ⟨hinj, hsurj⟩ := (φ.isInvertible_map hh hz).bijective
  obtain ⟨v, rfl⟩ := hsurj u
  have hv : fderiv ℝ R z v = v :=
    hinj ((DFunLike.congr_fun hD.symm v).trans hu)
  rw [hker _ hv, map_zero]

/-- A physical period determines a positive-time branch at the new mark.
Other crossings strictly before that period are immaterial. -/
theorem exists_periodic_return (hh : 0 < h 0) (ht : 0 < T)
    (hperiod : G ((h, z), T) = Physical.initial z) :
    ∃ b : Branch (0 : Fin 2) 0, φ.param z ∈ b.source ∧ b.time (φ.param z) = T ∧
      b.window ⊆ Ioo (T / 2) (3 * T / 2) ∧ b.map (φ.param z) = φ.map z := by
  have harc : arc (φ.param z) T = G ((h, z), φ.shift z) := by
    rw [φ.arc_eq.self_of_nhds T, add_comm]
    change Modal.flow (1 / 2000) h (Physical.initial z) (T + φ.shift z) = _
    rw [Modal.flow_add]
    change Modal.flow (1 / 2000) h (G ((h, z), T)) (φ.shift z) = _
    rw [hperiod]
    rfl
  have hm := φ.meets.self_of_nhds
  obtain ⟨b, hb, hbT, hw⟩ := exists_branch φ.adm (k := 0) (t := T) hh
    (by rw [harc]; exact hm.1) (by rw [harc]; exact hm.2.1)
    (Ioo_mem_nhds (half_lt_self ht) (by linarith : T < 3 * T / 2))
  refine ⟨b, hb, hbT, hw, ?_⟩
  change read 0 (arc (φ.param z) (b.time (φ.param z))) = φ.map z
  rw [hbT, harc]
  rfl

end Phase

/-- Transfer a genuine full-period return to the marked section, retaining
the linear conjugacy and an open smooth family at variable settings. -/
theorem periodic_conjugacy {R : Point → Point} {τ : Point → ℝ}
    (hh : 0 < h 0) (hz : z ∈ Physical.domain) (hd : DifferentiableAt ℝ R z)
    (hτ : ContinuousAt τ z) (hfix : R z = z) (ht : 0 < τ z)
    (hflow : ∀ᶠ y in 𝓝 z, G ((h, y), τ y) = Physical.initial (R y))
    (hker : ∀ u, fderiv ℝ R z u = u → u = 0) :
    ∃ φ : Phase h z, ∃ b : Branch (0 : Fin 2) 0, ∃ f : b.Family,
      φ.shift z ∈ Ico 0 (τ z) ∧ φ.param z ∈ b.source ∧
      b.time (φ.param z) = τ z ∧ b.window ⊆ Ioo (τ z / 2) (3 * τ z / 2) ∧
      b.map (φ.param z) = φ.map z ∧ settings h ∈ f.base ∧
      f.point (settings h) = φ.map z ∧ (fderiv ℝ φ.map z).IsInvertible ∧
      (b.flight (settings h) ∘ φ.map =ᶠ[𝓝 z] φ.map ∘ R) ∧
      fderiv ℝ (b.flight (settings h)) (φ.map z) ∘L fderiv ℝ φ.map z =
        fderiv ℝ φ.map z ∘L fderiv ℝ R z := by
  have hperiod : G ((h, z), τ z) = Physical.initial z := by
    rw [hflow.self_of_nhds, hfix]
  obtain ⟨φ, hφ⟩ := exists_phase hh hz ht hperiod
  obtain ⟨b, hb, hbt, hw, hbf⟩ := φ.exists_periodic_return hh ht hperiod
  have hD := φ.conjugate_derivative hz hd hτ hfix hflow hb hbt
  have hK := φ.transfer_kernel hh hz hD hker
  obtain ⟨f, hf, _, he⟩ := Branch.exists_family hb hbf hK
  exact ⟨φ, b, f, hφ, hb, hbt, hw, hbf, hf, he, φ.isInvertible_map hh hz,
    φ.conjugates hz hd.continuousAt hτ hfix hflow hb hbt, hD⟩

end Kirchhoff.Nearby
