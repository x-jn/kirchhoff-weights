module

public import Kirchhoff.Cascade.Cut
public import Kirchhoff.Dynamics.MarkReturn
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Moving an elementary section to a physical crossing

The section at arrival may omit a different oscillator from the section
at departure. The time difference between shifted marks includes both
phase corrections. Regularity of each coordinate change follows by
differentiating the flow backwards from the physical mark.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Kirchhoff.Modal.Mark

open Cascade.Cut (Base)

variable {ι E : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local phase shift carrying a section embedding to a positive crossing. -/
structure Landing (p : Base ι) (X : E → State ι) (τ : E → ℝ) (r : ι) (z : E) : Prop where
  smooth : ContDiffAt ℝ 1 X z
  shift : ContDiffAt ℝ 1 τ z
  meets : ∀ᶠ w in 𝓝 z, flow p.1.1 p.2 (X w) (τ w) ∈ sectionSet p.1.1 p.1.2 r

/-- Coordinates of a shifted physical mark. -/
def land (p : Base ι) (X : E → State ι) (τ : E → ℝ) (r : ι) (w : E) : Coords r :=
  read r (flow p.1.1 p.2 (X w) (τ w))

namespace Landing

variable {p : Base ι} {X Y : E → State ι} {τ σ T : E → ℝ}
    {r k : ι} {z : E} {F : E → E}

omit [DecidableEq ι] in
theorem of_smooth (hX : ContDiffAt ℝ ∞ X z) (hτ : ContDiffAt ℝ ∞ τ z)
    (h : ∀ᶠ w in 𝓝 z, flow p.1.1 p.2 (X w) (τ w) ∈ sectionSet p.1.1 p.1.2 r) :
    Landing p X τ r z :=
  ⟨hX.of_le (by simp), hτ.of_le (by simp), h⟩

theorem adm (h : Landing p X τ r z) : (p,land p X τ r z) ∈ admissible r :=
  read_mem_domain h.meets.self_of_nhds

theorem contDiff (h : Landing p X τ r z) : ContDiffAt ℝ 1 (land p X τ r) z := by
  have hf : ContDiffAt ℝ 1 (fun w => flow p.1.1 p.2 (X w) (τ w)) z :=
    ((contDiff_flow_state_time p.1.1 p.2).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt.comp
      (f := fun w => (X w,τ w)) z (h.smooth.prodMk h.shift)
  exact (contDiff_read r 1).contDiffAt.comp z hf

theorem near [CompleteSpace E] (h : Landing p X τ r z)
    (hi : (fderiv ℝ (land p X τ r) z).IsInvertible) :
    ∀ᶠ w in 𝓝 z, Landing p X τ r w ∧ (fderiv ℝ (land p X τ r) w).IsInvertible := by
  have hop : ∀ᶠ L in 𝓝 (fderiv ℝ (land p X τ r) z), L.IsInvertible := by
    obtain ⟨e,he⟩ := hi
    rw [← he]
    exact e.nhds
  filter_upwards [h.smooth.eventually (by simp), h.shift.eventually (by simp),
    eventually_eventually_nhds.mpr h.meets, (h.contDiff.continuousAt_fderiv (by simp)).eventually hop]
    with w hx ht hm hv
  exact ⟨⟨hx,ht,hm⟩,hv⟩

omit [DecidableEq ι] in
/-- The implicit phase shift through any prescribed positive crossing. -/
theorem exists_at [CompleteSpace E] {t : ℝ}
    (hX : ContDiffAt ℝ ∞ X z)
    (he : ∀ᶠ w in 𝓝 z, energy p.1.1 (X w) = p.1.2) (hr : 0 < p.2 r)
    (hx : (flow p.1.1 p.2 (X z) t).1 r = 0)
    (hv : 0 < (flow p.1.1 p.2 (X z) t).2 r) :
    ∃ τ, Landing p X τ r z ∧ τ z = t := by
  let f := fun u : E × ℝ => flow p.1.1 p.2 (X u.1) u.2
  have hf : ContDiffAt ℝ ∞ f (z,t) :=
    (contDiff_flow_state_time p.1.1 p.2).contDiffAt.comp
      (f := fun u : E × ℝ => (X u.1,u.2)) (z,t)
      ((hX.comp (z,t) contDiffAt_fst).prodMk contDiffAt_snd)
  have ht := (hasDerivAt_field_iff.mp (hasDerivAt_flow p.1.1 p.2 (X z) t)).1 r
  obtain ⟨τ,ht',hc,hu,_⟩ := Certificate.Event.exists_time
    (contDiffAt_pi.mp hf.fst r) hx ht (mul_pos hr hv).ne'
  have hs : Tendsto (fun w => (w,τ w)) (𝓝 z) (𝓝 (z,t)) := by
    rw [← ht']
    exact tendsto_id.prodMk_nhds hc.continuousAt
  refine ⟨τ, of_smooth hX hc ?_, ht'⟩
  filter_upwards [he, hu, hs.eventually
    ((contDiffAt_pi.mp hf.snd r).continuousAt.eventually (lt_mem_nhds hv))] with w hw hw' hw''
  exact ⟨hw',hw'',(energy_flow _ _ _ _).trans hw⟩

theorem arc_eq (h : Landing p X τ r z) :
    ∀ᶠ w in 𝓝 z, ∀ t, arc (p,land p X τ r w) t = flow p.1.1 p.2 (X w) (τ w + t) := by
  filter_upwards [h.meets] with w hw t
  exact (congrArg (fun x => flow p.1.1 p.2 x t) (lift_read hw)).trans (flow_add _ _ _ _ _).symm

/-- The only possible kernel direction of a phase shift is a multiple of
the physical vector field at the original state. -/
theorem kernel (h : Landing p X τ r z) (v : E) (hv : fderiv ℝ (land p X τ r) z v = 0) :
    fderiv ℝ X z v = (-fderiv ℝ τ z v) • field p.1.1 p.2 (X z) := by
  let q := (p,land p X τ r z)
  let t := -τ z
  let D (a : Params r × ℝ) := arc a.1 a.2
  let W (w : E) := ((p,land p X τ r w),-τ w)
  have back : D ∘ W =ᶠ[𝓝 z] X := by
    filter_upwards [h.arc_eq] with w hw
    change arc (p,land p X τ r w) (-τ w) = X w
    rw [hw, add_neg_cancel,flow_zero]
  have hD : DifferentiableAt ℝ D (q,t) :=
    (contDiffAt_arc h.adm t).differentiableAt (by simp)
  have ht : HasDerivAt (fun a => D (q,a)) (field p.1.1 p.2 (X z)) t := by
    have ha : D (q,t) = X z := back.self_of_nhds
    rw [← ha]
    exact hasDerivAt_flow p.1.1 p.2 (start q) t
  have ha := h.contDiff.differentiableAt (by simp)
  have hb := h.shift.differentiableAt (by simp)
  have hW : HasFDerivAt W _ z :=
    ((hasFDerivAt_const p z).prodMk ha.hasFDerivAt).prodMk hb.hasFDerivAt.neg
  have hzero : fderiv ℝ W z v = (0,-fderiv ℝ τ z v) := by
    rw [hW.fderiv]
    simp [hv]
  rw [← back.fderiv_eq, fderiv_comp z hD hW.differentiableAt,
    ContinuousLinearMap.comp_apply,hzero]
  exact DFunLike.congr_fun (Certificate.Event.time_partial hD ht) _

/-- A transverse section of the right dimension is a local coordinate
system for physical marks. No estimate uniform in the detuning is used. -/
theorem invertible [FiniteDimensional ℝ E] (h : Landing p X τ r z)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ (Coords r))
    (hrank : ∀ (v : E) (t : ℝ), fderiv ℝ X z v = t • field p.1.1 p.2 (X z) → v = 0) :
    (fderiv ℝ (land p X τ r) z).IsInvertible := by
  let A := fderiv ℝ (land p X τ r) z
  have hi : Function.Injective A := by
    intro v w hvw
    have hv : A (v-w) = 0 := by rw [map_sub,hvw,sub_self]
    exact sub_eq_zero.mp (hrank _ _ (h.kernel _ hv))
  exact ⟨(A.toLinearMap.linearEquivOfInjective hi hdim).toContinuousLinearEquiv,rfl⟩

variable (h : Landing p X τ r z) (h' : Landing p Y σ k (F z))
    (hf : ContinuousAt F z) (ht : ContinuousAt T z)
    (he : ∀ᶠ w in 𝓝 z, flow p.1.1 p.2 (X w) (T w) = Y (F w))

include h he in
theorem shifted :
    ∀ᶠ w in 𝓝 z, arc (p,land p X τ r w) (T w + σ (F w) - τ w) =
      flow p.1.1 p.2 (Y (F w)) (σ (F w)) := by
  filter_upwards [h.arc_eq,he] with w ha hw
  rw [ha, add_sub_cancel, flow_add, hw]

include h h' hf ht he in
/-- The outgoing phase shift is subtracted and the incoming shift added.
The result is an identity on a germ, so it also identifies both derivatives. -/
theorem germ {b : Branch r k} (hm : (p,land p X τ r z) ∈ b.source)
    (hw : T z + σ (F z) - τ z ∈ b.window) :
    b.time (p,land p X τ r z) = T z + σ (F z) - τ z ∧
      b.flight p ∘ land p X τ r =ᶠ[𝓝 z] land p Y σ k ∘ F := by
  have hc : ContinuousAt (fun w => (p, land p X τ r w)) z :=
    continuousAt_const.prodMk_nhds h.contDiff.continuousAt
  have hd : ContinuousAt (fun w => T w + σ (F w) - τ w) z :=
    (ht.add (h'.shift.continuousAt.comp hf)).sub h.shift.continuousAt
  have hg : ∀ᶠ w in 𝓝 z,
      b.time (p,land p X τ r w) = T w + σ (F w) - τ w ∧
      b.flight p (land p X τ r w) = land p Y σ k (F w) := by
    filter_upwards [hc.eventually (b.isOpen_source.eventually_mem hm),
      hd.eventually (b.isOpen_window.eventually_mem hw),
      hf.eventually h'.meets, h.shifted (σ := σ) he] with w hs hd' hk ha
    have hb := (b.unique _ hs _ hd').mp (by
      change (arc (p,land p X τ r w) _).1 k = 0
      rw [ha]
      exact hk.1)
    refine ⟨hb,?_⟩
    change read k (arc (p,land p X τ r w) (b.time (p,land p X τ r w))) = _
    rw [hb,ha]
    rfl
  exact ⟨hg.self_of_nhds.1,hg.mono fun _ hw => hw.2⟩

include h h' hf ht he in
/-- Realize the central flight, including the change of omitted mode. -/
theorem exists_fly (hk : 0 < p.2 k) (hd : 0 < T z + σ (F z) - τ z) :
    ∃ b : Branch r k, (p,land p X τ r z) ∈ b.source ∧
      b.time (p,land p X τ r z) = T z + σ (F z) - τ z ∧
      b.window ⊆ Ioi 0 ∧ b.flight p ∘ land p X τ r =ᶠ[𝓝 z] land p Y σ k ∘ F := by
  have ha := (h.shifted (σ := σ) he).self_of_nhds
  obtain ⟨b,hm,hbt,hwin⟩ := exists_branch (t := T z + σ (F z) - τ z) h.adm hk
    (by rw [ha]; exact h'.meets.self_of_nhds.1)
    (by rw [ha]; exact h'.meets.self_of_nhds.2.1) (Ioi_mem_nhds hd)
  exact ⟨b,hm,hbt,hwin,(h.germ h' hf ht he hm (hbt ▸ b.time_mem _ hm)).2⟩

end Landing
end Kirchhoff.Modal.Mark
