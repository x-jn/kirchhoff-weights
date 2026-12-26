module

public import Kirchhoff.Cascade.EdgeSampling
public import Kirchhoff.Cascade.SignedSampling
public import Kirchhoff.Cascade.CutAssembly
public import Kirchhoff.Cascade.PhysicalSelection

@[expose] public section

/-!
# Sampling the continuations selected by the frequency factors

The active subsystem has two or three coordinates according to the edge.
The fixed three-coordinate family used to exclude resonance may insert
an extra zero pair on a planar edge. This insertion and the later signs of
the section charts preserve every passive coefficient and every cut time.
-/

noncomputable section

namespace Kirchhoff.Cascade.EdgeSampling

open Modal Modal.Mark Factors EdgeTypes MarkTemplates

variable {a f g β E : ℝ} {y : Key → MarkTemplates.Pair} {T : Key → ℝ}
    {p : ℕ} [NeZero p] {σ : Type*} {b : Values p} {tag : ℕ → σ}
    {c : Cuts p σ} {x : Points p σ} {A : ℕ → PassiveRoute.Piece}


/-- Changing signs along the active orbits does not change their sampling
of the passive reference. -/
theorem Samples.signed (h : Samples β E a f g b tag c x A)
    (ho : ∀ k, (c k).Orbit (base β E a f g b k) (x k))
    {v : ∀ k : K p σ, Axis k → ℝ} (he : ∀ k i, v k i ^ 2 = 1)
    (hl : ∀ k, v k (r k) = 1) (hr : ∀ k, v k (t k) = 1)
    (hf : ∀ k z, ‖(c k).frame z‖ = ‖z‖) :
    Samples β E a f g b tag
      (fun k => (c k).signed (he k) (hl k) (hr k))
      (fun k => (c k).signedPath (he k) (hf k) (x k)) A := by
  constructor
  · intro m
    let q := atIndex p tag m
    exact (h.profile m).trans ((ho q).signed_profile (he q) (hl q) (hf q)).symm
  · intro m
    let q := atIndex p tag m
    exact (h.left m).trans
      ((c q).signed_leftTimes (he q) (hl q) (hr q) (hf q) _ _).symm
  · intro m
    let q := atIndex p tag m
    exact (h.right m).trans
      ((c q).signed_rightTimes (he q) (hl q) (hr q) (hf q) _ _).symm


variable (P : CutAssembly.System a f g β E y T)

/-- Use the single family selected before aligning the signs. -/
def connections (b : Values p) : ℕ → PassiveRoute.Piece :=
  PassiveRoute.sequence
    (pieces a β y T (fun _ : Unit => CutAssembly.w P)
      (fun _ => CutAssembly.L P) (fun _ => CutAssembly.R P))
    a f g b (fun _ => ())

def branches (k : K p σ) := (P (phase k)).b

def paths (b : Values p) (k : K p σ) :=
  (P (phase k)).x (EdgeTypes.freq a f g b k)

theorem paths_orbit (h : ∀ m, edgeData a f g b m ∈ CutAssembly.U P) (k : K p σ) :
    (branches P k).Orbit (base β E a f g b k) (paths P b k) :=
  ((P (phase k)).continued (EdgeTypes.freq a f g b k) (h k.1.val).2).toOrbit

theorem paths_profile (b : Values p) (k : K p σ) :
    let d := EdgeTypes.data a f g b k
    Factors.profile β (triple d) (CutAssembly.w P d) =
      Factors.profile β (EdgeTypes.freq a f g b k) (start (base β E a f g b k, paths P b k 0)) := by
  intro d
  exact ModalTail.lifted_profile (placement d.1)
    (fun i => congrFun (placement_active d) i) β _


/-- The periodic list of normalized active types samples exactly the
passive route supplied by the frequency selection. -/
theorem paths_sample (ha : 0 < a) (b : Values p) (tag : ℕ → σ) :
    Samples β E a f g b tag (branches P) (paths P b) (connections P b) := by
  constructor
  · intro m
    let k := atIndex p tag m
    change Factors.profile β (triple (edgeData a f g b m)) (CutAssembly.w P (edgeData a f g b m)) =
      Factors.profile β (EdgeTypes.freq a f g b k) (start (base β E a f g b k, paths P b k 0))
    rw [← data_index ha f g b tag m]
    exact paths_profile P b k
  · intro m
    let k := atIndex p tag m
    change CutAssembly.L P (edgeData a f g b m) =
      (branches P k).leftTimes (base β E a f g b k) (paths P b k)
    rw [← data_index ha f g b tag m]
    rfl
  · intro m
    let k := atIndex p tag m
    change CutAssembly.R P (edgeData a f g b m) =
      (branches P k).rightTimes (base β E a f g b k) (paths P b k)
    rw [← data_index ha f g b tag m]
    rfl

end Kirchhoff.Cascade.EdgeSampling
