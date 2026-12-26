module

public import Kirchhoff.Cascade.EdgeGeometry
public import Kirchhoff.Cascade.EdgeMargin

@[expose] public section

/-!
# Active profiles of the chosen signed itinerary

The spectral estimates are first made on the native section of either
end. The permutation used by the flight places both sets of estimates
in the source ordering. The angular and spectral margins remain uniform,
including when a period has two different incident section dimensions.
-/

noncomputable section

namespace Kirchhoff.Cascade.EdgeTypes

open Modal Modal.Mark Factors MarkTemplates

variable {p : ℕ} [NeZero p] {a f g β E μ ν η : ℝ} {b : Values p}
  {B : Fin 4 → Return} {y : Key → Pair} {T : Key → ℝ}

/-- Evaluating the period on a slot of the edge amounts to evaluating
the native table on the corresponding slot of that endpoint. -/
theorem periodTable_eq (β E : ℝ) (ha : 0 < a) (f g : ℝ) (b : Values p)
    (y : Key → Pair) (B : Fin 4 → Return) (d : Bool) (k : K p Bool) (i : S k) :
    periodTable β E a f g b y B d k i =
      Cut.endpointTable β E a (phase k) (pair k) B y d (freq a f g b k) (axes k d i) := by
  unfold Cut.endpointTable Cut.supportPoint
  rw [edge_of_freq b ha]
  rfl

theorem periodTable_block (ha : 0 < a)
    (h : ∀ (k : K p Bool) d i,
      MarkedFrames.Block (Cut.endpointTable β E a (phase k) (pair k) B y d (freq a f g b k) i))
    (d : Bool) (k : K p Bool) (j : S k) :
    MarkedFrames.Block (periodTable β E a f g b y B d k j) := by
  rw [periodTable_eq β E ha]
  exact h _ _ _


/-- All slots retain the common rate and angular separation after
reordering. A smaller rate may be used for simultaneous orbital decay. -/
theorem periodTable_margin (ha : 0 < a) (hν : μ ≤ ν)
    (h : ∀ (k : K p Bool) d,
      MarkedFrames.Margin (Cut.endpointTable β E a (phase k) (pair k) B y d (freq a f g b k)) ν η)
    (d : Bool) (k : K p Bool) : MarkedFrames.Margin (periodTable β E a f g b y B d k) μ η := by
  constructor
  · intro i
    simp only [periodTable_eq β E ha]
    obtain ⟨hu,hs⟩ := (h k d).1 (axes k d i)
    exact ⟨(Real.exp_le_exp.mpr hν).trans hu, hs.trans (Real.exp_le_exp.mpr (neg_le_neg hν))⟩
  · intro i s
    rw [periodTable_eq β E ha]
    exact (h k d).2 _ s

variable (P : CutAssembly.System a f g β E y T) (b : Values p)

/-- The actual derivative profile after the periodic factor choice,
including both signs for every residue. -/
abbrev derivatives (hframe : ∀ u, (P u).b.frame = CutFrame.frame u) :
    Trial.Active.Derivatives (S (p := p) (σ := Bool)) :=
  fun k => (signedCut P k).A (Cut.params β E (freq a f g b k)) (signedPath P b hframe k)


/-- A supported continuation on the mark neighborhood supplies both
the branch domain and period identities at every selected endpoint. -/
theorem support_data {V : Set Key}
    (hV : ∀ k d, endKey a f g b k d ∈ V)
    (hB : ∀ u ∈ V, let q := atSection β E u.2 (y u)
      q ∈ (B u.1).source ∧ (B u.1).time q = T u) :
    (∀ k d, point β E a f g b y k d ∈ (branch a f g b B k d).source) ∧
    (∀ k d, (branch a f g b B k d).time (point β E a f g b y k d) =
      T (endKey a f g b k d)) :=
  ⟨fun k d => (hB _ (hV k d)).1, fun k d => (hB _ (hV k d)).2⟩

theorem endKey_mem {V : Set Key} {U : Set EdgeData}
    (hb : ∀ m, edgeData a f g b m ∈ U)
    (hu : ∀ d, Set.MapsTo (key a d) U V) (k : K p Bool) (d : Bool) :
    endKey a f g b k d ∈ V :=
  hu d (hb k.1.val)


private theorem profiles_of_windows (ha : 0 < a)
    (hframe : ∀ u, (P u).b.frame = CutFrame.frame u)
    (hsrc : ∀ k d, point β E a f g b y k d ∈ (branch a f g b B k d).source)
    (hT : ∀ k d, (branch a f g b B k d).time (point β E a f g b y k d) =
      T (endKey a f g b k d))
    (hμ : ∀ u, μ ≤ (P u).μ) (hν : μ ≤ ν)
    (hblock : ∀ (k : K p Bool) d i,
      MarkedFrames.Block (Cut.endpointTable β E a (phase k) (pair k) B y d (freq a f g b k) i))
    (hmargin : ∀ (k : K p Bool) d,
      MarkedFrames.Margin (Cut.endpointTable β E a (phase k) (pair k) B y d (freq a f g b k)) ν η)
    (hcuts : ∀ k : K p Bool, (signedCut P k).Continued
      (P (phase k)).μ (P (phase k)).C (P (phase k)).K (Cut.params β E (freq a f g b k))
      (signedPath P b hframe k)
      (ε P k false • included k (point β E a f g b y k false))
      (ε P k true • included k (point β E a f g b y k true)))
    (hw : ∀ k : K p Bool,
      T (endKey a f g b k false) / clock a k false ∈ (signedCut P k).left.window ∧
      T (endKey a f g b k true) / clock a k true ∈ (signedCut P k).right.window) :
    Trial.Active.Profiles (derivatives P b hframe)
      (periodTable β E a f g b y B false) (periodTable β E a f g b y B true) μ := by
  refine signed_profiles (z := (β,E)) (H := freq a f g b) (c := clock a)
    (q := point β E a f g b y) (B := branch a f g b B)
    (ν := fun k => (P (phase k)).μ) (C := fun k => (P (phase k)).C)
    (D := fun k => (P (phase k)).K) hcuts (ε_unit P) (signed_frame P hframe)
    hsrc (fun _ _ => rfl) (point_pair b ha) (fun k d => pow_pos ha _)
    ?_ ?_ (periodTable_block ha hblock) (fun k => hμ (phase k))
    (fun d k => (periodTable_margin ha hν hmargin d k).1)
  · intro k
    rw [hT]
    exact (hw k).1
  · intro k
    rw [hT]
    exact (hw k).2

/-- The exact signed family already used to select the passive products
provides the active variational hypotheses. No estimate on a finite
truncation or on a solution of the matching problem is required. -/
theorem active_profiles (ha : 0 < a)
    (hb : ∀ m, edgeData a f g b m ∈ CutAssembly.U P)
    (hframe : ∀ u, (P u).b.frame = CutFrame.frame u)
    (hsrc : ∀ k d, point β E a f g b y k d ∈ (branch a f g b B k d).source)
    (hT : ∀ k d, (branch a f g b B k d).time (point β E a f g b y k d) =
      T (endKey a f g b k d))
    (hμ : ∀ u, μ ≤ (P u).μ) (hν : μ ≤ ν)
    (hblock : ∀ (k : K p Bool) d i,
      MarkedFrames.Block (Cut.endpointTable β E a (phase k) (pair k) B y d (freq a f g b k) i))
    (hmargin : ∀ (k : K p Bool) d,
      MarkedFrames.Margin (Cut.endpointTable β E a (phase k) (pair k) B y d (freq a f g b k)) ν η) :
    Trial.Active.Profiles (derivatives P b hframe)
      (periodTable β E a f g b y B false) (periodTable β E a f g b y B true) μ :=
  profiles_of_windows P b ha hframe hsrc hT hμ hν hblock hmargin
    (signed_continued P b ha hb hframe) (signed_windows P b ha hb)

end Kirchhoff.Cascade.EdgeTypes
