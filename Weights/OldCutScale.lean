module

public import Weights.OldCutBox
public import Weights.OldCutFlight

@[expose] public section

/-!
# A frequency bound before choosing the periods of the factor array

The two low frequencies are strictly positive on the entire box because
they are the receiving axes of the left branch and of the central
flight. No lower bound on the other frequencies is used here.
-/

noncomputable section
namespace Kirchhoff.Weights.Old

open Cascade Cascade.MarkTemplates Filter Metric Set Gevrey.Averaging
open CutReference Coupled

variable {a f g β E δ D : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}
    {P : CutAssembly.System a f g β E y T} {X : Four m P}

structure EdgeBounds (P : CutAssembly.System a f g β E y T) (r : Fin 4)
    (δ C : ℝ) : Prop where
  one : 1 ≤ C
  beta : ∀ p ∈ inputs a f g β E r δ, Admissible C p.1.1
  energy : ∀ p ∈ inputs a f g β E r δ, p.1.2 ≤ C
  rate : ∀ p ∈ inputs a f g β E r δ, ∀ i, |p.2 i| ≤ C
  square : ∀ p ∈ inputs a f g β E r δ, ∀ i, p.2 i ^ 2 ≤ C
  low : ∀ p ∈ inputs a f g β E r δ, ∀ n,
    C⁻¹ ≤ p.2 (omitted (CutFrame.r r) (CutFrame.k r) n)

theorem edge_bounds (h : Room X δ D) (r : Fin 4) :
    ∀ᶠ C : ℝ in atTop, EdgeBounds P r δ C := by
  let K := inputs a f g β E r δ
  have hK := compact_inputs a f g β E r δ
  have hb := compact_admissible hK (f := fun p => p.1.1) (by fun_prop) (inputs_positive h r)
  obtain ⟨V,hV⟩ := hK.exists_bound_of_continuousOn
    (f := fun p => p.1.2) (by fun_prop)
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn
    (f := fun p => p.2) (by fun_prop)
  have hc (p) (hp : p ∈ K) := (X r).continued p (inputs_inside h r hp)
  have hl := compact_admissible hK (f := fun p => p.2 (CutFrame.r r)) (by fun_prop)
    (fun p hp => (P r).b.left.freq _ ((hc p hp).mem (-1)).1)
  have hu := compact_admissible hK (f := fun p => p.2 (CutFrame.k r)) (by fun_prop)
    (fun p hp => (P r).b.fly.freq _ ((hc p hp).mem 0).1)
  have hi (p) (hp : p ∈ K) (i) : |p.2 i| ≤ L := (norm_le_pi_norm _ _).trans (hL p hp)
  filter_upwards [eventually_ge_atTop 1,hb,eventually_ge_atTop V,eventually_ge_atTop L,
    eventually_ge_atTop (L^2),hl,hu] with C hC hb' hV' hL' hs hl' hu'
  refine ⟨hC,hb',fun p hp => (le_abs_self _).trans ((hV p hp).trans hV'),
    fun p hp i => (hi p hp i).trans hL',?_,?_⟩
  · intro p hp i
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hi p hp i) _).trans hs
  · intro p hp n
    unfold omitted
    split
    · exact (hu' p hp).1
    · exact (hl' p hp).1

theorem all_edge_bounds (h : Room X δ D) :
    ∀ᶠ C : ℝ in atTop, ∀ r, EdgeBounds P r δ C :=
  eventually_all.mpr (edge_bounds h)

end Kirchhoff.Weights.Old
