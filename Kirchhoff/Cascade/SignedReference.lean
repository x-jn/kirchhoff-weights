module

public import Kirchhoff.Cascade.ReferenceCuts
public import Kirchhoff.Cascade.ReferenceEdge
public import Kirchhoff.Cascade.EdgeSignedCut

@[expose] public section

/-!
# The signed marked values at the two ends of a cut

The sign lift is chosen chronologically. Its value on the supported G
pair determines the common mark, while every external component of
the limiting section remains zero.
-/

noncomputable section

namespace Kirchhoff.Cascade.EdgeTypes

open Modal Modal.Mark MarkTemplates Factors

variable {p : ℕ} [NeZero p] {a f g β E : ℝ} {y : Key → Pair} {T : Key → ℝ}
    (P : CutAssembly.System a f g β E y T) (b : Values p)

/-- The marked endpoint in the unmarked source-slot order. -/
def signedMark (d : Bool) (k : K p Bool) : Coords (r k) :=
  ε P k d • included k (point β E a f g b y k d)

theorem signedMark_eq (d : Bool) :
    signedMark P b d =
      markSide (fun k c => signedPoint (ε P k c) (point β E a f g b y k c)) d := by
  funext k
  rw [signedMark, markSide, included_epsilon]

theorem signed_supported (d : Bool) :
    Trial.Reference.Supported I (signedMark P b d) := by
  rw [signedMark_eq]
  exact marks_supported _ d

theorem signed_joined (ha : 0 < a) (hf : ∀ u d, signs P u d 0 = 1) (N : ℕ) :
    Trial.Reference.Joined I (signedMark P b false) (signedMark P b true)
      (kind (N := N) p (tags (signs P))) := by
  rw [signedMark_eq, signedMark_eq]
  exact marks_joined (signed_point_join P b ha hf)

/-- A signed profile sampled in physical coordinates uses its actual
positive section flight at every step, including the central one. -/
theorem signed_flight (ha : 0 < a) (hb : ∀ m, edgeData a f g b m ∈ CutAssembly.U P)
    (hframe : ∀ u, (P u).b.frame = CutFrame.frame u) (k : K p Bool)
    (n : ℤ) :
    let z := Trial.Reference.phase (signedCut P k) β E (signedPath P b hframe k)
    let d := Trial.Reference.duration (signedCut P k) β E (signedPath P b hframe k)
      (freq a f g b k) n
    0 < d ∧ z n ∈ sectionSet β E (if n ≤ 0 then r k else t k) ∧
      flow β (freq a f g b k) (z n) d = z (n+1) ∧
      z (n+1) ∈ sectionSet β E (if n+1 ≤ 0 then r k else t k) :=
  let h := (signed_continued P b ha hb hframe k).toOrbit
  ⟨Trial.Reference.duration_pos h n, Trial.Reference.phase_marked h n,
    Trial.Reference.flow_duration h n, Trial.Reference.phase_marked h (n+1)⟩


/-- The full set of identities needed for truncated endpoint matching
is uniform in the waiting list and the number of generations. -/
theorem signed_reference (ha : 0 < a) (hb : ∀ m, edgeData a f g b m ∈ CutAssembly.U P)
    (hframe : ∀ u, (P u).b.frame = CutFrame.frame u)
    (hsec : ∀ u, y (key a false (Profile.nominal a f g u)) ∈ sectionSet β E 0)
    {μ B : ℝ} (hμ : ∀ u, μ ≤ (P u).μ) (hB : ∀ u, (P u).C ≤ B) :
    (∀ d, Trial.Reference.Supported I (signedMark P b d)) ∧
    (∀ N, Trial.Reference.Joined I (signedMark P b false) (signedMark P b true)
      (kind (N := N) p (tags (signs P)))) ∧
    Trial.Reference.Converges (fun k n => signedPath P b hframe k n)
      (signedMark P b false) (signedMark P b true) μ B := by
  refine ⟨signed_supported P b, signed_joined P b ha (signs_first P ha hsec), ?_⟩
  intro k i
  have h := (signed_continued P b ha hb hframe k).geometric
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hB (phase k)) (Real.exp_pos _).le)
  split
  · next hi => exact h.left_profile_bound (hμ _) hi
  · next hi => exact h.right_profile_bound (hμ _) (lt_of_not_ge hi)

end Kirchhoff.Cascade.EdgeTypes
