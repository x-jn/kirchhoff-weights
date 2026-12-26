module

public import Kirchhoff.Cascade.PhysicalSampling
public import Kirchhoff.Cascade.EdgeSignedCut
public import Kirchhoff.Cascade.EdgeBranches

@[expose] public section

/-!
# Passive cells for the signed reference table

The same physical pieces that pass the spectral exclusions determine all
the cell comparisons. The table may use either allowed orientation of each
edge type. Both orientations give the same nominal passive route.
-/

noncomputable section

namespace Kirchhoff.Cascade.EdgeSampling

open Factors EdgeTypes MarkTemplates
open Trial (Step Node)

variable {a f g β E : ℝ} {y : Key → MarkTemplates.Pair} {T : Key → ℝ}
    {p : ℕ} [NeZero p] {b : Values p} {tag : ℕ → Bool}
    (P : CutAssembly.System a f g β E y T)
    (hframe : ∀ u, (P u).b.frame = CutFrame.frame u)
    {N B : ℕ} {w : ℕ → ℕ} {D : Trial.Data N w Gluing.Pair} {τ : Node N w → ℝ}

/-- The family enters the selection with a single unit tag. -/
abbrev selectedRoute (b : Values p) :=
  PassiveRoute.route a f g b (connections P b)


theorem signed_samples (ha : 0 < a) (h : ∀ m, edgeData a f g b m ∈ CutAssembly.U P)
    (tag : ℕ → Bool) :
    Samples β E a f g b tag (signedCut P) (signedPath P b hframe) (connections P b) :=
  (paths_sample P ha b tag).signed (paths_orbit P h)
    edgeSign_unit (fun k => edgeSign_first k false) (fun k => edgeSign_first k true)
    (fun k => frame_norm P hframe (phase k))

theorem signed_orbit (h : ∀ m, edgeData a f g b m ∈ CutAssembly.U P) (k : K p Bool) :
    (signedCut P k).Orbit (base β E a f g b k) (signedPath P b hframe k) :=
  (paths_orbit P h k).signed (edgeSign_unit k)
    (edgeSign_first k false) (edgeSign_first k true) (frame_norm P hframe (phase k))

theorem signed_cellMatch (ha : 0 < a) (h : ∀ m, edgeData a f g b m ∈ CutAssembly.U P)
    (hd : D.ref = table tag (signedPath P b hframe))
    (ht : ∀ s t, Step s t → τ s =
      duration β E a f g b tag (signedCut P) (signedPath P b hframe) s) :
    Far.CellMatch β E a B (selectedRoute P b) (Ω a f g b) D τ :=
  (signed_samples P hframe ha h tag).cellMatch ha (signed_orbit P hframe h)
    (signed_frame P hframe) hd ht


/-- Bridge from the branch selection's clock identity at arbitrary inputs
to the nominal clock on the sampled reference. -/
theorem trialClock_table {σ : Type*} (β E a f g : ℝ) (b : Values p) (tag : ℕ → σ)
    (c : Cuts p σ) (x : Points p σ) (s : Node N w) :
    trialClock β E a f g b tag c (table tag x) s =
      duration β E a f g b tag c x s := by
  dsimp only [trialClock, duration]
  rw [extract_table]
  rfl

theorem signed_cellMatch_of_clock (ha : 0 < a) (h : ∀ m, edgeData a f g b m ∈ CutAssembly.U P)
    (hd : D.ref = table tag (signedPath P b hframe))
    (ht : ∀ s t, Step s t → τ s = trialClock β E a f g b tag (signedCut P) D.ref s) :
    Far.CellMatch β E a B (selectedRoute P b) (Ω a f g b) D τ := by
  apply signed_cellMatch P hframe ha h hd
  intro s t st
  rw [ht s t st, hd, trialClock_table]

/-- The passive coefficients are invariant under arbitrary retagging when
the only signed data are on the active side. -/
theorem connections_retag {σ : Type*} (b : Values p) (tag : ℕ → σ) :
    PassiveRoute.sequence
      (pieces a β y T (fun _ : σ => CutAssembly.w P)
        (fun _ => CutAssembly.L P) (fun _ => CutAssembly.R P))
      a f g b tag = connections P b := rfl

end Kirchhoff.Cascade.EdgeSampling
