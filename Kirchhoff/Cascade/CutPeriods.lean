module

public import Kirchhoff.Cascade.EdgeTypes
public import Kirchhoff.Cascade.MarkedDiagonal

@[expose] public section

/-!
# The period blocks in a physical cut

A mark is recorded first in the two supported physical modes. Each
incident edge embeds this point into its own active system. The
dimension of a section and the omitted pair may both change. The
internal period is nevertheless the same derivative at the same
supported return. Every remaining block is a passive period transfer.
-/

noncomputable section

namespace Kirchhoff.Cascade.EdgeTypes

open Modal Modal.Mark MarkTemplates Filter
open scoped Topology

abbrev free : {i : Fin 2 // i ≠ 0} := ⟨1,by decide⟩

theorem free_unique (i : {i : Fin 2 // i ≠ 0}) : i = free := by
  obtain ⟨i,hi⟩ := i
  fin_cases i
  · exact (hi rfl).elim
  · rfl

/-- Different return windows through the same supported period give
identical internal derivatives. -/
theorem internal_eq {B D : Return} {q : Point} (hb : q ∈ B.source) (hd : q ∈ D.source)
    (he : B.time q = D.time q) : B.internalBlock q free = D.internalBlock q free := by
  have htime : B.time =ᶠ[𝓝 q] D.time := by
    have hx : D.time q ∈ B.window := he ▸ B.time_mem q hb
    filter_upwards [B.isOpen_source.mem_nhds hb, D.isOpen_source.mem_nhds hd,
      (D.contDiffAt_time hd).continuousAt.eventually (B.isOpen_window.mem_nhds hx)]
      with x h₁ h₂ h₃
    exact (B.unique _ h₁ _ h₃).mp (D.height_zero h₂)
  have hf : B.flight q.1 =ᶠ[𝓝 q.2] D.flight q.1 := by
    have hp : Tendsto (fun z => (q.1,z)) (𝓝 q.2) (𝓝 q) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hp.eventually htime] with z hz
    change read _ (arc (q.1,z) (B.time (q.1,z))) = read _ (arc (q.1,z) (D.time (q.1,z)))
    rw [hz]
  rw [Branch.internalBlock, Branch.internalBlock, hf.fderiv_eq]

variable {p : ℕ} {σ : Type*}

/-- A period block in the common slot numbering of an edge. The
parameter c is the rate of the supported clock in the edge's units. -/
def period (k : K p σ) (d : Bool) (B : Return) (q : Point) (H : Axis k → ℝ) (c : ℝ)
    (j : S k) : Directions.PairOp :=
  B.modalBlock (pair k d) q H c free (axes k d j)

variable {k : K p σ} {d : Bool} {B D : Return} {q : Point} {H : Axis k → ℝ} {c : ℝ}


@[simp] theorem period_internal (k : K p σ) (d : Bool) (B : Return)
    (q : Point) (H : Axis k → ℝ) (c : ℝ) :
    period k d B q H c (I k) = B.internalBlock q free := by
  rw [period, axes_internal]
  exact B.modalBlock_internal _ _ _ _ _

theorem period_external (B : Return) (q : Point) (H : Axis k → ℝ) (c : ℝ)
    {j : S k} (hj : j ≠ I k) :
    period k d B q H c j =
      passiveTransfer q.1.1.1 q.1.2 (start q) (H (axes k d j).val / c) (B.time q) := by
  have hne : axes k d j ≠ inside k d := (axes_internal k d) ▸ (axes k d).injective.ne hj
  exact ite_eq_right hne

theorem period_hyperbolic (hb : q ∈ B.source) (hf : ∀ i, q.1.2 i ≠ 0)
    (hs : Hyperbolic.Saddle (B.internalBlock q free)) (ht : 0 ≤ B.time q)
    (hout : ∀ j ∉ Set.range (pair k d), 2 < |Hill.trace
      (Hill.profile q.1.1.1 q.1.2 (start q)) (B.time q) (H j / c)|)
    (j : S k) : MarkedFrames.Block (period k d B q H c j) :=
  B.modalBlock_hyperbolic (pair k d) hb hf free free_unique hs ht hout (axes k d j)


/-- The same two supported coordinates expressed in the slot ordering
at the initial cut. The other coordinates are zero. -/
def included (k : K p σ) (q : Point) : Coords (r k) :=
  includeCoords (pair k false) 0 q.2

theorem coordinates_included (k : K p σ) (d : Bool) (q : Point) :
    Trial.ProfileFlight.coordinates (axes k d) (included k q) =
      includeCoords (pair k d) 0 q.2 := by
  cases d
  · rfl
  · exact CutFrame.frame_symm_include (phase k) _

theorem included_internal (k : K p σ) (q : Point) : included k q (I k) = q.2 free :=
  includeCoords_eval (pair k false) 0 q.2 free

theorem included_external (q : Point) {j : S k} (hj : j ≠ I k) : included k q j = 0 := by
  apply includeCoords_zero
  rintro ⟨i,hi⟩
  fin_cases i
  · exact j.property hi.symm
  · exact hj (Subtype.ext hi.symm)

/-- Diagonal decomposition of the actual derivative in the chosen
slot order, including the section hitting time. -/
theorem period_derivative (C : Branch (pair k d 0) (pair k d 0))
    (hb : q ∈ B.source) (hh : ∀ i, H (pair k d i) = c * q.1.2 i) (hc : c ≠ 0)
    (hC : extendParams (pair k d) H q ∈ C.source) (ht : B.time q / c ∈ C.window)
    (v : Coords (r k)) (j : S k) :
    fderiv ℝ (Trial.ProfileFlight.transform (axes k d) (axes k d) C (q.1.1,H))
      (included k q) v j = period k d B q H c j (v j) := by
  refine Trial.ProfileFlight.fderiv_transform_block _ _ _ ?_
    (B.modalBlock (pair k d) q H c free) ?_ _ _
  · rw [coordinates_included]
    exact hC
  · rw [coordinates_included]
    exact B.fderiv_flight_modalBlock (pair k d) C hb hh hc hC ht free free_unique


variable {b : Cut (r k) (t k)}

theorem left_derivative
    (h : b.Fixed 0 (q.1.1,H) (included k q))
    (hb : q ∈ B.source) (hh : ∀ i, H (pair k false i) = c * q.1.2 i) (hc : c ≠ 0)
    (ht : B.time q / c ∈ b.left.window) (v : Coords (r k)) (j : S k) :
    fderiv ℝ (fun z => b.map 0 ((q.1.1,H),z)) (included k q) v j =
      period k false B q H c j (v j) :=
  period_derivative b.left hb hh hc h.mem.1 ht v j

theorem right_derivative
    (h : b.Fixed 2 (q.1.1,H) (included k q))
    (hframe : b.frame = CutFrame.frame (phase k))
    (hb : q ∈ B.source) (hh : ∀ i, H (pair k true i) = c * q.1.2 i) (hc : c ≠ 0)
    (ht : B.time q / c ∈ b.right.window) (v : Coords (r k)) (j : S k) :
    fderiv ℝ (fun z => b.map 2 ((q.1.1,H),z)) (included k q) v j =
      period k true B q H c j (v j) := by
  have hC : ((q.1.1,H),b.frame.symm (included k q)) ∈ b.right.source := h.mem.1
  rw [hframe, show (CutFrame.frame (phase k)).symm (included k q) =
    includeCoords (pair k true) 0 q.2 from CutFrame.frame_symm_include _ _] at hC
  have he : (fun z => b.map 2 ((q.1.1,H),z)) =
      Trial.ProfileFlight.transform (axes k true) (axes k true) b.right (q.1.1,H) := by
    funext z
    change b.frame (b.right.map ((q.1.1,H),b.frame.symm z)) = _
    rw [hframe]
    rfl
  rw [he]
  exact period_derivative b.right hb hh hc hC ht v j

end Kirchhoff.Cascade.EdgeTypes
