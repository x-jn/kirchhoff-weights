module

public import Weights.ClusterActive
public import Unified.RestoreLabels

@[expose] public section

/-!
# Passing from the finite spectral support to physical labels

The active sum is unchanged by padding the central signals with
zero outside the support. Both the two- and the three-mode arcs use
this same identification.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset Cascade
open Damping.Arcs (Active)
open Unified.Stage.Restore (support)
open scoped Classical

variable {M : ℕ} {A : Finset Label}

def retained (M : ℕ) (A : Finset Label) : Finset (support M) :=
  univ.filter fun j => j.val ∈ A

@[simp] theorem mem_retained (j : support M) : j ∈ retained M A ↔ j.val ∈ A := by
  simp [retained]

theorem retained_sum (hA : A ⊆ support M)
    {f : support M → ℝ} {g : Label → ℝ} (h : ∀ j : support M, j.val ∈ A → f j = g j.val) :
    ∑ j ∈ retained M A, f j = ∑ l ∈ A, g l := by
  apply sum_bij (fun j _ => j.val)
  · exact fun j hj => (mem_retained j).mp hj
  · exact fun _ _ _ _ hxy => Subtype.ext hxy
  · exact fun j hj => ⟨⟨j,hA hj⟩,(mem_retained _).mpr hj,rfl⟩
  exact fun j hj => h j ((mem_retained j).mp hj)

theorem retained_card (hA : A ⊆ support M) : (retained M A).card = A.card := by
  have hu := retained_sum hA (f := fun _ => 1) (g := fun _ => 1) (fun _ _ => rfl)
  simpa using hu

def byLabel {E : Type*} [Zero E] (v : support M → E) (l : Label) :=
  if h : l ∈ support M then v ⟨l,h⟩ else 0

@[simp] theorem byLabel_apply {E : Type*} [Zero E] (v : support M → E) (j : support M) :
    byLabel v j.val = v j := by rw [byLabel,dite_eq_left j.property]

theorem mass_labels (hA : A ⊆ support M) (x : support M → ℝ → ℝ) (t : ℝ) :
    Damping.Arcs.mass A (byLabel x) t = ∑ j ∈ retained M A, x j t ^ 2 :=
  (retained_sum hA (f := fun j => x j t ^ 2) (g := fun l => byLabel x l t ^ 2)
    (fun _ _ => by rw [byLabel_apply])).symm

theorem active_labels {H T : ℝ} {ρ d : support M → ℝ} {c : ℝ → ℝ}
    {x v : support M → ℝ → ℝ} (hA : A ⊆ support M)
    (h : Active (retained M A) H T ρ d c x v) :
    Active A H T (byLabel ρ) (byLabel d) c (byLabel x) (byLabel v) := by
  refine ⟨⟨h.control,?_,?_⟩,(retained_card hA) ▸ h.card,?_,?_,?_⟩
  · intro l hl
    simpa only [byLabel,dite_eq_left (hA hl)] using
      h.damp ⟨l,hA hl⟩ ((mem_retained _).mpr hl)
  · intro l hl
    simpa only [byLabel,dite_eq_left (hA hl)] using
      h.solves ⟨l,hA hl⟩ ((mem_retained _).mpr hl)
  · intro l hl
    simpa only [byLabel,dite_eq_left (hA hl)] using
      h.freq ⟨l,hA hl⟩ ((mem_retained _).mpr hl)
  · intro l hl
    simpa only [byLabel,dite_eq_left (hA hl)] using
      h.drag ⟨l,hA hl⟩ ((mem_retained _).mpr hl)
  · intro l hl
    simpa only [byLabel,dite_eq_left (hA hl)] using
      h.initial ⟨l,hA hl⟩ ((mem_retained _).mpr hl)

end Kirchhoff.Weights.Cluster
