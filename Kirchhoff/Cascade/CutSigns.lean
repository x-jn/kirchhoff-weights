module

public import Kirchhoff.Cascade.CutLinear
public import Kirchhoff.Cascade.SignedBlock

@[expose] public section

/-!
# Both signs of a supported mark use the same period matrices

The supported source in a cut may have its retained pair negated.
Every other retained pair at the limiting mark is zero. The derivative
therefore agrees with the one computed from the original supported
section, including on the external pair. This permits the physical
periods to be chosen before the chronological sign lifts.
-/

noncomputable section

namespace Kirchhoff.Cascade.EdgeTypes

open Modal Modal.Mark MarkTemplates BoundedContinuousFunction

variable {p : ℕ} {σ : Type*} {k : K p σ} {B : Return} {q : Point}
    {H : Axis k → ℝ} {b : Cut (r k) (t k)} {ε c : ℝ}

theorem left_signed_derivative
    (h : b.Fixed 0 (q.1.1,H) (ε • included k q))
    (he : ε^2 = 1)
    (hb : q ∈ B.source) (hh : ∀ i, H (pair k false i) = c * q.1.2 i) (hc : 0 < c)
    (ht : B.time q / c ∈ b.left.window) (v : Coords (r k)) (j : S k) :
    fderiv ℝ (fun z => b.map 0 ((q.1.1,H),z)) (ε • included k q) v j =
      period k false B q H c j (v j) :=
  B.fderiv_signed_modalBlock (pair k false) b.left hb hh hc he h.mem.1 ht
    free free_unique v j

theorem right_signed_derivative
    (h : b.Fixed 2 (q.1.1,H) (ε • included k q))
    (he : ε^2 = 1) (hframe : b.frame = CutFrame.frame (phase k))
    (hb : q ∈ B.source) (hh : ∀ i, H (pair k true i) = c * q.1.2 i) (hc : 0 < c)
    (ht : B.time q / c ∈ b.right.window) (v : Coords (r k)) (j : S k) :
    fderiv ℝ (fun z => b.map 2 ((q.1.1,H),z)) (ε • included k q) v j =
      period k true B q H c j (v j) := by
  have hC : ((q.1.1,H),b.frame.symm (ε • included k q)) ∈ b.right.source := h.mem.1
  refine h.right_blocks (axes k true) hframe
    (T := B.modalBlock (pair k true) q H c free) ?_ v j
  rw [map_smul, hframe, show (CutFrame.frame (phase k)).symm (included k q) =
    includeCoords (pair k true) 0 q.2 from CutFrame.frame_symm_include _ _] at hC ⊢
  exact B.fderiv_signed_modalBlock (pair k true) b.right hb hh hc he hC ht free free_unique

section Family

variable {b : ∀ k : K p σ, Cut (r k) (t k)}
    {x : ∀ k : K p σ, ℤ →ᵇ Coords (r k)} {ν C D : K p σ → ℝ}
    {B : K p σ → Bool → Return} {q : K p σ → Bool → Point}
    {z : ℝ × ℝ} {H : ∀ k : K p σ, Axis k → ℝ}
    {c ε : K p σ → Bool → ℝ} {μ : ℝ}

theorem signed_profiles
    (hcut : ∀ k, (b k).Continued (ν k) (C k) (D k) (z,H k) (x k)
      (ε k false • included k (q k false)) (ε k true • included k (q k true)))
    (he : ∀ k d, ε k d ^ 2 = 1)
    (hframe : ∀ k, (b k).frame = CutFrame.frame (phase k))
    (hb : ∀ k d, q k d ∈ (B k d).source)
    (hz : ∀ k d, (q k d).1.1 = z)
    (hH : ∀ k d i, H k (pair k d i) = c k d * (q k d).1.2 i)
    (hc : ∀ k d, 0 < c k d)
    (hl : ∀ k, (B k false).time (q k false) / c k false ∈ (b k).left.window)
    (hr : ∀ k, (B k true).time (q k true) / c k true ∈ (b k).right.window)
    (hblock : ∀ d k i, MarkedFrames.Block (periods B q H c d k i))
    (hμ : ∀ k, μ ≤ ν k)
    (hgap : ∀ d k, UniformInverse.Profile.Gap μ
      (fun i => (MarkedFrames.axes (periods B q H c d k i)).b)
      (fun i => (MarkedFrames.axes (periods B q H c d k i)).b⁻¹)) :
    Trial.Active.Profiles (S := S (p := p) (σ := σ)) (fun k => (b k).A (z,H k) (x k))
      (periods B q H c false) (periods B q H c true) μ := by
  suffices h :
      (∀ k, UniformInverse.TrivialKernel ((b k).A (z,H k) (x k))) ∧
      (∀ k, UniformInverse.Profile.AtMark ((b k).A (z,H k) (x k))
        (Wiring.block (MarkedFrames.frames (periods B q H c false) k)) Filter.atBot μ) ∧
      (∀ k, UniformInverse.Profile.AtMark ((b k).A (z,H k) (x k))
        (Wiring.block (MarkedFrames.frames (periods B q H c true) k)) Filter.atTop μ) from
    ⟨h.1,h.2.1,h.2.2,hblock false,hblock true⟩
  refine Cut.pullback_gap hcut hμ (hblock false) (hblock true) (hgap false) (hgap true) ?_ ?_
  · intro k v i
    have h := (hcut k).first
    rw [← hz k false] at h ⊢
    exact left_signed_derivative h (he k false) (hb k false)
      (hH k false) (hc k false) (hl k) v i
  · intro k v i
    have h := (hcut k).last
    rw [← hz k true] at h ⊢
    exact right_signed_derivative h (he k true) (hframe k) (hb k true)
      (hH k true) (hc k true) (hr k) v i

end Family


/-- The signed representative of the supported point in its positive
section. It retains both scalar parameters and both frequencies. -/
def signedPoint (ε : ℝ) (q : Point) : Point := (q.1, ε • q.2)

@[simp] theorem signedPoint_params (ε : ℝ) (q : Point) :
    (signedPoint ε q).1 = q.1 := rfl

@[simp] theorem included_epsilon (k : K p σ) (ε : ℝ) (q : Point) :
    included k (signedPoint ε q) = ε • included k q :=
  map_smul (includeCoords (pair k false) 0) ε q.2

@[simp] theorem included_epsilon_internal (k : K p σ) (ε : ℝ) (q : Point) :
    included k (signedPoint ε q) (I k) = ε • q.2 free := by
  rw [included_epsilon, Pi.smul_apply, included_internal]

theorem included_epsilon_external (ε : ℝ) (q : Point) {j : S k} (hj : j ≠ I k) :
    included k (signedPoint ε q) j = 0 :=
  included_external _ hj

theorem signedPoint_start (hb : q ∈ B.source) (he : ε^2 = 1) :
    start (signedPoint ε q) = reflectPairs (retainedSign 0 ε) (start q) := by
  rw [signedPoint, ← retainedSign_params]
  exact start_signedParams (B.valid hb) (retainedSign_sq _ he) (by simp [retainedSign])

end Kirchhoff.Cascade.EdgeTypes
