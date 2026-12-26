module

public import Kirchhoff.Dynamics.MarkedWords

@[expose] public section

/-!
# A transverse change of phase with arbitrary signs

A change of sign in the low oscillator can exchange the two orientations
of a zero crossing. Selecting the event on the reflected trajectory keeps
the positive-velocity convention. The derivative of the resulting change
of section is invertible, even when the high-frequency parameter vanishes.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Kirchhoff.Nearby

open Certificate Modal.Mark

variable {e : Fin 2 → ℝ} {h : Freq} {z : Point} {T : ℝ}

/-- A positive crossing on the reflected path with smooth nearby shift. -/
structure SignedPhase (e : Fin 2 → ℝ) (h : Freq) (z : Point) where
  signs : ∀ i, e i ^ 2 = 1
  shift : Point → ℝ
  smooth : ContDiffAt ℝ ∞ shift z
  meets : ∀ᶠ w in 𝓝 z, Modal.reflectPairs e (G ((h, w), shift w)) ∈
    sectionSet (1 / 2000) (1001 / 2000) 0

namespace SignedPhase

theorem contDiff_reflect (e : Fin 2 → ℝ) : ContDiff ℝ ∞ (Modal.reflectPairs e) := by
  unfold Modal.reflectPairs
  fun_prop

theorem exists_at (he : ∀ i, e i ^ 2 = 1) (hh : 0 < h 0) (hz : z ∈ Physical.domain)
    (hx : x ((h, z), T) = 0) (hv : 0 < e 0 * p ((h, z), T)) :
    ∃ φ : SignedPhase e h z, φ.shift z = T := by
  have hg := phase_path_smooth h hz T
  have hd : ContDiffAt ℝ ∞ (fun w : Point × ℝ => x ((h, w.1), w.2)) (z, T) :=
    contDiffAt_pi.mp hg.fst 0
  obtain ⟨τ, hτ, hs, hroot, _⟩ := Event.exists_time hd hx (dx (h, z) T)
    (mul_ne_zero hh.ne' (right_ne_zero_of_mul hv.ne'))
  refine ⟨⟨he, τ, hs, ?_⟩, hτ⟩
  have hpin : Tendsto (fun w => (w, τ w)) (𝓝 z) (𝓝 (z, T)) := by
    rw [← hτ]
    exact tendsto_id.prodMk_nhds hs.continuousAt
  have hp : ContinuousAt (fun w : Point × ℝ => e 0 * p ((h, w.1), w.2)) (z, T) :=
    continuousAt_const.mul (contDiffAt_pi.mp hg.snd 0).continuousAt
  filter_upwards [Physical.domain_open.mem_nhds hz, hroot,
    hpin.eventually (hp.eventually (lt_mem_nhds hv))] with w hw hxw hvw
  exact ⟨mul_eq_zero_of_right _ hxw, hvw, (Modal.energy_reflect he _ _).trans
    ((Modal.energy_flow (1 / 2000) h (Physical.initial w) (τ w)).trans
      (Physical.initial_energy_of_pos (z := w) hw))⟩

variable (φ : SignedPhase e h z)

/-- The independent coordinates of the new mark. -/
def map (w : Point) : Marked :=
  read 0 (Modal.reflectPairs e (G ((h, w), φ.shift w)))

def param (w : Point) : Params (0 : Fin 2) := (settings h, φ.map w)

theorem adm : φ.param z ∈ admissible 0 := by
  change read 0 (Modal.reflectPairs e (G ((h, z), φ.shift z))) ∈ domain (1 / 2000) (1001 / 2000) 0
  exact read_mem_domain φ.meets.self_of_nhds

theorem start_eq : ∀ᶠ w in 𝓝 z, start (φ.param w) = Modal.reflectPairs e (G ((h, w), φ.shift w)) :=
  φ.meets.mono fun _ hw => lift_read hw

theorem contDiffAt_map (hz : z ∈ Physical.domain) : ContDiffAt ℝ ∞ φ.map z := by
  have hb : ContDiffAt ℝ ∞ (fun w => G ((h, w), φ.shift w)) z :=
    ContDiffAt.comp₂ (g := fun w : Point × ℝ => G ((h, w.1), w.2))
      (f₁ := id) (f₂ := φ.shift) (phase_path_smooth h hz (φ.shift z))
      contDiffAt_id φ.smooth
  exact (contDiff_read (0 : Fin 2) ∞).contDiffAt.comp z ((contDiff_reflect e).contDiffAt.comp z hb)

theorem contDiffAt_param (hz : z ∈ Physical.domain) : ContDiffAt ℝ ∞ φ.param z :=
  contDiffAt_const.prodMk (φ.contDiffAt_map hz)

theorem arc_eq : ∀ᶠ w in 𝓝 z, ∀ s, arc (φ.param w) s = Modal.reflectPairs e (G ((h, w), φ.shift w + s)) := by
  filter_upwards [φ.start_eq] with w hw s
  unfold arc
  rw [hw, Modal.flow_reflect φ.signs, G_add]
  rfl

theorem back_eq :
    ∀ᶠ w in 𝓝 z, arc (φ.param w) (-φ.shift w) = Modal.reflectPairs e (Physical.initial w) := by
  filter_upwards [φ.arc_eq] with w hw
  rw [hw, add_neg_cancel, G_zero]

/-- Reverse the local section change by solving the low-velocity
event in negative time. -/
theorem exists_left_inverse (hh : 0 < h 0) (hz : z ∈ Physical.domain) :
    ∃ ψ : Marked → Point, ContDiffAt ℝ ∞ ψ (φ.map z) ∧ ψ ∘ φ.map =ᶠ[𝓝 z] id := by
  let q := φ.map z
  let t := -φ.shift z
  let A := fun w : Marked × ℝ =>
    Modal.flow (1 / 2000) h (Modal.reflectPairs e (start (settings h, w.1))) w.2
  let v := fun w : Marked × ℝ => (A w).2 0
  have hA : ContDiffAt ℝ ∞ A (q, t) := by
    have hg : ContDiffAt ℝ ∞ (fun w : Marked × ℝ => (settings h, w.1)) (q, t) :=
      contDiffAt_const.prodMk contDiffAt_fst
    have hS := (contDiffAt_start φ.adm).comp
      (f := fun w : Marked × ℝ => (settings h, w.1)) (q, t) hg
    exact (Modal.contDiff_flow_state_time (1 / 2000) h).contDiffAt.comp (q, t)
      (((contDiff_reflect e).contDiffAt.comp (q, t) hS).prodMk contDiffAt_snd)
  have hback : ∀ᶠ w in 𝓝 z, A (φ.map w, -φ.shift w) = Physical.initial w := by
    filter_upwards [φ.back_eq] with w hw
    dsimp only [A]
    rw [Modal.flow_reflect φ.signs]
    change Modal.reflectPairs e (arc (φ.param w) (-φ.shift w)) = _
    rw [hw, Modal.reflect_involution φ.signs]
  have hAz : A (q, t) = Physical.initial z := hback.self_of_nhds
  have hvc : ContDiffAt ℝ ∞ v (q, t) := contDiffAt_pi.mp hA.snd 0
  have hv0 : v (q, t) = 0 := by rw [show v (q, t) = (A (q, t)).2 0 from rfl, hAz]; rfl
  have hd : HasDerivAt (fun s => v (q, s))
      (-h 0 * Modal.coeff (1 / 2000) (A (q, t)) * (A (q, t)).1 0) t :=
    (Modal.hasDerivAt_field_iff.mp
      (Modal.hasDerivAt_flow (1 / 2000) h (Modal.reflectPairs e (start (φ.param z))) t)).2 0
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
    filter_upwards [ht.eventually hu, hback] with w hw hw'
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
  have hhit : arc (φ.param y) (t y) = Modal.reflectPairs e (G ((h, R y), φ.shift (R y))) := by
    rw [ha, show φ.shift y + t y = τ y + φ.shift (R y) from by dsimp [t]; ring]
    rw [G_add, hf]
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

theorem marked_saddle_of_conjugacy {x : Point} {φ : SignedPhase e h x}
    {b : Branch (0 : Fin 2) 0} {M : Point →L[ℝ] Point}
    (hs : Hyperbolic.Saddle M) (hi : (fderiv ℝ φ.map x).IsInvertible)
    (he : fderiv ℝ (b.flight (settings h)) (φ.map x) ∘L fderiv ℝ φ.map x =
      fderiv ℝ φ.map x ∘L M) :
    Hyperbolic.Saddle (markedLinear b h (φ.map x)) := by
  let T := markedPair.symm.toLinearMap.comp (fderiv ℝ φ.map x).toLinearMap
  have ht : Function.Injective T := markedPair.symm.injective.comp hi.bijective.1
  apply saddle_of_conjugacy hs ht
  intro v
  change markedPair.symm (fderiv ℝ (b.flight (settings h)) (φ.map x)
    (markedPair (markedPair.symm (fderiv ℝ φ.map x v)))) =
      markedPair.symm (fderiv ℝ φ.map x (M v))
  rw [LinearEquiv.apply_symm_apply]
  exact congrArg markedPair.symm (DFunLike.congr_fun he v)

end SignedPhase

end Kirchhoff.Nearby
