module

public import Kirchhoff.Certificate.Columns
public import Kirchhoff.Certificate.Postprocess

@[expose] public section

/-!
# From the integrated columns to the derivative in rectangle coordinates

The two integrated variations are fixed-time derivatives with respect to
the physical section chart, evaluated along the columns of its source frame.
After the time correction they give the two derivatives of the unsigned
return. The centre can have a different flight time from the box point.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff
namespace Kirchhoff.Certificate.Physical

variable {i : Fin 91} {z : Point} {t : ℝ}

/-- Real second-order and primitive data at an arbitrary point of node `i`. -/
def trace (i : Fin 91) (z : Point) : ℝ → Taylor.State ℝ :=
  Taylor.state (Section.orbit i z.1 z.2)

theorem trace_x (i : Fin 91) (z : Point) (t : ℝ) : (trace i z t).q 0 = x (z, t) := rfl

theorem trace_y (i : Fin 91) (z : Point) (t : ℝ) : (trace i z t).q 1 = y (z, t) := rfl

theorem trace_p (i : Fin 91) (z : Point) (t : ℝ) : (trace i z t).d 0 = p (z, t) :=
  Section.orbit_p i z.1 z.2 t

theorem trace_v (i : Fin 91) (z : Point) (t : ℝ) :
    (trace i z t).d 1 / (18 / 5) = v (z, t) := by
  rw [show (trace i z t).d 1 = 18 / 5 * v (z, t) from Section.orbit_q i z.1 z.2 t]
  ring

theorem trace_stiff (i : Fin 91) (z : Point) (t : ℝ) :
    EventBox.stiff (trace i z t) = c (z, t) := by
  rw [c_eq]
  rfl

/-- The event certified by a finite window agrees with the least positive zero of
the low velocity for the exact flow. -/
theorem time_eq_of_trace (ht : EventBox.IsReturn (trace i z) t) : time z = t := by
  apply Event.firstTime_eq ht.positive
  · rw [← trace_p i z t]
    exact ht.stop
  · intro s hs
    rw [← trace_p i z s]
    exact ht.first s hs

/-- Apply the derivative of the fixed-time flow to an actual frame column. -/
theorem fderiv_path_frame (hz : Section.InBox i true z.1 z.2) (j : Fin 2) (t : ℝ) :
    fderiv ℝ (fun w => path w t) z (Section.dy i j, Section.dv i j) =
      Modal.flowTangent (1 / 2000) frequencies (initial z)
        (Section.variation i z.1 z.2 j) t := by
  have hi : DifferentiableAt ℝ initial z := hz.contDiffAt_phase.differentiableAt (by simp)
  have hφ : DifferentiableAt ℝ (fun u => Modal.flow (1 / 2000) frequencies u t) (initial z) :=
    ((Modal.contDiff_flow_state_time (1 / 2000) frequencies).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
  unfold path Modal.flowTangent
  rw [fderiv_fun_comp z hφ hi, ContinuousLinearMap.comp_apply]
  have he : fderiv ℝ initial z (Section.dy i j, Section.dv i j) =
      Section.variation i z.1 z.2 j := hz.fderiv_phase j
  rw [he]

private theorem fixed_columns (hz : Section.InBox i true z.1 z.2) (j : Fin 2) (t : ℝ) :
    let d := (Section.dy i j, Section.dv i j)
    let V := Modal.flowTangent (1 / 2000) frequencies (initial z) (Section.variation i z.1 z.2 j) t
    fderiv ℝ (fun w => p (w, t)) z d = V.2 0 ∧
    fderiv ℝ (fun w => y (w, t)) z d = V.1 1 ∧
    fderiv ℝ (fun w => v (w, t)) z d = V.2 1 := by
  have hpath : DifferentiableAt ℝ (fun w => path w t) z :=
    ((G_smooth hz t).differentiableAt (by simp)).comp z
      (differentiableAt_id.prodMk (differentiableAt_const t))
  have hp := (hasFDerivAt_apply 0 (path z t).2).comp z hpath.hasFDerivAt.snd
  have hy := (hasFDerivAt_apply 1 (path z t).1).comp z hpath.hasFDerivAt.fst
  have hv := (hasFDerivAt_apply 1 (path z t).2).comp z hpath.hasFDerivAt.snd
  let d := (Section.dy i j, Section.dv i j)
  dsimp only
  rw [← fderiv_path_frame hz j t]
  exact ⟨DFunLike.congr_fun hp.fderiv d, DFunLike.congr_fun hy.fderiv d,
    DFunLike.congr_fun hv.fderiv d⟩

/-- At every time, the physical-coordinate formula applied to the actual
fixed-time derivatives agrees with the column expression used by the evaluator. -/
theorem raw_column_trace (hz : Section.InBox i true z.1 z.2) (j : Fin 2) (t : ℝ) :
    let d := (Section.dy i j, Section.dv i j)
    Event.raw_column (18/5) (x (z,t)) (c (z,t)) (y (z,t)) (v (z,t))
      (fderiv ℝ (fun w => p (w,t)) z d)
      (fderiv ℝ (fun w => y (w,t)) z d)
      (fderiv ℝ (fun w => v (w,t)) z d) =
        EventBox.rawColumn (trace i z t) j := by
  obtain ⟨hp, hy, hv⟩ := fixed_columns hz j t
  have hq : (trace i z t).d (Taylor.right j) / (18 / 5) =
      (Section.tangent i z.1 z.2 j t).2 1 := by
    change deriv (Section.orbit i z.1 z.2 (Taylor.right j)) t / (18 / 5) = _
    rw [Section.orbit_tangent_q]
    ring
  dsimp only
  rw [hp, hy, hv, EventBox.rawColumn, trace_x, trace_stiff, trace_y, trace_v, hq,
      show (trace i z t).d (Taylor.left j) = _ from Section.orbit_tangent_p i z.1 z.2 j t,
      show (trace i z t).q (Taylor.right j) = _ from Section.orbit_tangent_y i z.1 z.2 j t]
  rfl

/-- The unsigned return is smooth at every physical point covered by the box. -/
theorem raw_return_smooth (hz : Section.InBox i true z.1 z.2) :
    ContDiffAt ℝ ∞ (Event.rawReturn time y v) z := by
  have ha := (contDiffAt_id (𝕜 := ℝ)).prodMk (time_smooth hz).1
  exact ((y_smooth hz _).comp z ha).prodMk ((v_smooth hz _).comp z ha)

/-- The first-root variation is evaluated on the actual chart tangent, including
its low-position component. This equality needs no interval hypothesis. -/
theorem raw_return_deriv_trace (hz : Section.InBox i true z.1 z.2)
    (ht : EventBox.IsReturn (trace i z) t) (j : Fin 2) :
    fderiv ℝ (Event.rawReturn time y v) z (Section.dy i j, Section.dv i j) =
      EventBox.rawColumn (trace i z t) j := by
  obtain ⟨hτ, hzero⟩ := time_smooth hz
  have hd : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hx : x (z,t) < 0 := ht.negative
  exact (Event.raw_return_column ((p_smooth hz t).differentiableAt hd) (dp z t)
    (mul_ne_zero (c_pos _).ne' hx.ne) ((y_smooth hz t).differentiableAt hd)
    ((v_smooth hz t).differentiableAt hd) (dy z t) (dv z t) (hτ.differentiableAt hd)
    (time_eq_of_trace ht) hzero _).trans (raw_column_trace hz j t)

theorem returnMap_deriv_trace (hz : Section.InBox i true z.1 z.2)
    (ht : EventBox.IsReturn (trace i z) t) (j : Fin 2) :
    fderiv ℝ (returnMap i) z (Section.dy i j, Section.dv i j) =
      Event.highSign i.val • EventBox.rawColumn (trace i z t) j := by
  rw [returnMap_deriv hz, time_eq_of_trace ht]
  exact congrArg (fun w : Point => Event.highSign i.val • w) (raw_column_trace hz j t)

/-- The unsigned map from frame coordinates, to which the integer postprocessor applies. -/
def rawInFrame (i : Fin 91) : Point → Point :=
  Event.rawReturn time y v ∘ fun w => Section.center i + Event.frameMap (input i) w

theorem rawInFrame_zero (i : Fin 91) :
    rawInFrame i 0 = Event.rawReturn time y v (Section.center i) := by
  simp only [rawInFrame, Function.comp_apply, map_zero, add_zero]

private def axis (j : Fin 2) : Point := if j = 0 then (1, 0) else (0, 1)

private theorem frame_axis (i : Fin 91) (j : Fin 2) :
    Event.frameMap (input i) (axis j) = (Section.dy i j, Section.dv i j) := by
  fin_cases j <;> simp [Event.frameMap_apply, Section.dy, Section.dv, Section.dyNum,
    Section.dvNum, Section.frame, axis]

theorem inBox_source {w : Point} (i : Fin 91) (hw : ‖w‖ ≤ Section.radius) :
    let z := Section.center i + Event.frameMap (input i) w
    Section.InBox i true z.1 z.2 := by
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hw
  exact Section.point_inBox i hw.1 hw.2

private theorem rawInFrame_columns {w : Point} (hw : ‖w‖ ≤ Section.radius)
    (ht : EventBox.IsReturn (trace i (Section.center i + Event.frameMap (input i) w)) t) :
    DifferentiableAt ℝ (rawInFrame i) w ∧
    ∀ j : Fin 2, fderiv ℝ (rawInFrame i) w (axis j) =
      EventBox.rawColumn (trace i (Section.center i + Event.frameMap (input i) w) t) j := by
  have hz := inBox_source i hw
  have h := ((raw_return_smooth hz).differentiableAt (by simp)).hasFDerivAt.comp w
    ((Event.frameMap (input i)).hasFDerivAt.const_add (Section.center i))
  refine ⟨h.differentiableAt, ?_⟩
  intro j
  unfold rawInFrame
  rw [h.fderiv, ContinuousLinearMap.comp_apply, frame_axis]
  exact raw_return_deriv_trace hz ht j

/-- The raw centre and both derivatives in the table refer to the true ODE return.
The two runs need only have their own first-stop certificates. -/
theorem raw_return_bounds (i : Fin 91)
    (h : ∀ z : Point, Section.InBox i true z.1 z.2 →
      ∃ t₀ t, EventBox.IsReturn (trace i (Section.center i)) t₀ ∧
        EventBox.IsReturn (trace i z) t ∧
        EventBox.OutputMem (Table.output i) (trace i z 0)
          (trace i (Section.center i) t₀) (trace i z t)) :
    Table.RawBounds i (rawInFrame i) := by
  constructor
  · obtain ⟨t₀, t, h₀, _, hm⟩ := h (Section.center i) (Section.center_inBox i true)
    rw [rawInFrame_zero, Event.rawReturn, time_eq_of_trace h₀, ← trace_y i, ← trace_v i]
    exact ⟨hm.y, hm.vvel⟩
  · intro w hw
    let z := Section.center i + Event.frameMap (input i) w
    obtain ⟨t₀, t, _, ht, hm⟩ := h z (inBox_source i hw)
    obtain ⟨hd, hcols⟩ := rawInFrame_columns hw ht
    refine ⟨hd, ?_⟩
    rw [show ((1,0) : Point) = axis 0 by rfl, show ((0,1) : Point) = axis 1 by rfl,
      hcols 0, hcols 1]
    exact ⟨hm.yu, hm.vu, hm.ys, hm.vs⟩

end Kirchhoff.Certificate.Physical
