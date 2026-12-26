module

public import Kirchhoff.Cascade.CutUniform
public import Kirchhoff.Cascade.EdgeLinear
public import Kirchhoff.Cascade.PhysicalSelection

@[expose] public section

/-!
# An active frequency domain for the physical selection

Intersect the flight windows with the spectral neighbourhood. The common
rate can be reduced before choosing the frequency width or period. The
same restrictions then hold on every residue of every selected array.
-/

noncomputable section

namespace Kirchhoff.Cascade.CutAssembly

open Set Filter Factors MarkTemplates Modal Modal.Mark
open scoped Topology

variable {a f g β E d D μ : ℝ} {y : Key → Pair} {T : Key → ℝ}
  {B : Fin 4 → Return} {V : Set Key} {P : System a f g β E y T}

/-- The supported physical return at each normalized key. -/
structure ReturnsOn (a f g β E : ℝ) (V : Set Key) (y : Key → Pair)
    (T : Key → ℝ) (B : Fin 4 → Return) : Prop where
  near : ∀ r : Fin 4, V ∈ 𝓝 (key a false (Profile.nominal a f g r))
  continuous : ContinuousOn y V
  duration : ContinuousOn T V
  pos : ∀ k ∈ V, 0 < T k
  section_mem : ∀ k ∈ V, y k ∈ sectionSet β E 0
  returns : ∀ k ∈ V, flow β k.2 (y k) (T k) = y k
  branch : ∀ k ∈ V, let q := atSection β E k.2 (y k)
    q ∈ (B k.1).source ∧ (B k.1).time q = T k


def endpointMargins (β E a : ℝ) (y : Key → Pair) (B : Fin 4 → Return)
    (μ : ℝ) (r : Fin 4) (h : Rates r) : Prop :=
  ∀ s : Bool, let t := Cut.endpointTable β E a r (pair r) B y s h
              (∀ i, MarkedFrames.Block (t i)) ∧ MarkedFrames.Margin t μ μ

/-- Common frequency conditions seen by both the trial and the reference. -/
def domain (P : System a f g β E y T) (B : Fin 4 → Return)
    (d D μ : ℝ) : Set EdgeData :=
  {e | e ∈ room P d D ∧ endpointMargins β E a y B μ e.1 (active e)}

theorem domain_subset : domain P B d D μ ⊆ U P := fun _ he => he.1.1

/-- A positive rate for the active solve on a neighbourhood of all four
templates. It is at most the decay rate of each continued orbit. -/
theorem Bounds.domain_near {W : ∀ r : Fin 4, Set (Rates r)}
    (h : Bounds P d D) (hw : ∀ r, W r ∈ 𝓝 (active (Profile.nominal a f g r)))
    (hs : ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ r, ∀ z ∈ W r, endpointMargins β E a y B ν r z) :
    ∃ μ : ℝ, 0 < μ ∧ (∀ r, μ ≤ (P r).μ) ∧
      ∀ r : Fin 4, Profile.template a f g r ⁻¹' domain P B d D μ ∈ 𝓝 (fun _ => 1) := by
  have hl : ∀ᶠ ν : ℝ in 𝓝[>] 0, ν < d :=
    (gt_mem_nhds h.pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨μ,hμ,hμ',hm⟩ := (eventually_mem_nhdsWithin.and (hl.and hs)).exists
  refine ⟨μ,hμ,fun r => hμ'.le.trans (h.rate r),?_⟩
  intro r
  filter_upwards [h.near r, active_near (hw r)] with z hz hW
  exact ⟨hz, hm r _ hW⟩

variable {p : ℕ} [NeZero p] {b : Values p}
  {S : Set EdgeData} {N : ℕ} {n : ℕ → ℕ} {R₀ : HalfStay.Route}

open EdgeTypes (K point endKey periodTable kind_card kind I)

/-- Reindexing the supported branch into the two slots of each
signed edge type preserves both its domain and its full return time. -/
theorem ReturnsOn.edge (h : ReturnsOn a f g β E V y T B)
    (hS : ∀ m, edgeData a f g b m ∈ S) (hV : ∀ s, MapsTo (key a s) S V)
    (k : K p Bool) (s : Bool) :
    point β E a f g b y k s ∈ (EdgeTypes.branch a f g b B k s).source ∧
      (EdgeTypes.branch a f g b B k s).time (point β E a f g b y k s) = T (endKey a f g b k s) :=
  h.branch _ (EdgeTypes.endKey_mem b hS hV k s)

theorem ReturnsOn.geometry (h : ReturnsOn a f g β E V y T B)
    (ha : 0 < a) (hS : ∀ m, edgeData a f g b m ∈ S) (hV : ∀ s, MapsTo (key a s) S V)
    (tag : ℕ → Bool)
    (hU : R₀.U = physicalPeriods a f g b (coeffAt β a f g b y)
      (physicalDuration a f g b T)) :
    Trial.Active.Geometry (kind := kind (N := N) p tag) I (kind_card p tag)
      (periodTable β E a f g b y B false) (periodTable β E a f g b y B true) R₀ n :=
  EdgeTypes.geometry ha tag hU
    (fun m => h.section_mem _ (atMark_mem hS hV m))
    (fun m => (h.pos _ (atMark_mem hS hV m)).le)
    (fun k s => (h.edge hS hV k s).1) (fun k s => (h.edge hS hV k s).2)

end Kirchhoff.Cascade.CutAssembly
