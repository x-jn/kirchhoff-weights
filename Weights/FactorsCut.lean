module

public import Weights.FactorsTransfer
public import Kirchhoff.Cascade.CutWindows

@[expose] public section

/-!
# Simultaneous bounds on all three types of return along a continued cut

The right-hand returns use the target frame. The compact sets include
both fixed endpoints and all the visits of the corresponding tag. No
enumeration of the duration of a stay is needed.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Modal Modal.Mark ParameterBounds Metric Set BoundedContinuousFunction
open Filter Topology
open scoped ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}

def cutTransfer (b : Cut r k) : Fin 3 → Params r × ℝ → Directions.Op
  | 0 => branchTransfer b.left
  | 1 => branchTransfer b.fly
  | _ => fun z => branchTransfer b.right (b.target z.1,z.2)

def cutStep (b : Cut r k) (j : Fin 3) (z : Params r × ℝ) : ℝ × Directions.Op :=
  (b.time j z.1, cutTransfer b j z)

theorem smooth_step {b : Cut r k} {j : Fin 3} {z : Params r × ℝ} (hz : z.1 ∈ b.source j) :
    ContDiffAt ℝ ∞ (cutStep b j) z := by
  refine ((b.smooth_time (j := j) hz.1).comp z contDiffAt_fst).prodMk ?_
  fin_cases j
  · exact smooth_branch (b := b.left) (z := z) hz.1
  · exact smooth_branch (b := b.fly) (z := z) hz.1
  · have ht : ContDiffAt ℝ ∞ (fun y : Params r × ℝ => (b.target y.1,y.2)) z :=
      (b.smooth_target.contDiffAt.comp z contDiffAt_fst).prodMk contDiffAt_snd
    have hc := (smooth_branch (b := b.right) (z := (b.target z.1,z.2)) hz.1).comp z ht
    exact hc

/-- Joint compactness handles perturbations of both physical parameters,
all active frequencies, the section variable and the passive frequency. -/
theorem cut_bounds (b : Cut r k) {S : Fin 3 → Set (Params r × ℝ)}
    (hs : ∀ j, IsCompact (S j)) (hS : ∀ j, ∀ z ∈ S j, z.1 ∈ b.source j) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ j,
      (∀ z ∈ cthickening R (S j), z.1 ∈ b.source j) ∧ Bound (S j) R C (cutStep b j) := by
  choose d hd hd' using fun j => (hs j).exists_cthickening_subset_open
    ((b.open_source j).preimage continuous_fst) (fun z hz => hS j z hz)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j, t ≤ d j :=
    eventually_all.mpr fun j => (ge_mem_nhds (hd j)).filter_mono nhdsWithin_le_nhds
  obtain ⟨e,he,he'⟩ := (eventually_mem_nhdsWithin.and hsmall).exists
  obtain ⟨R,C,hR,hC,h⟩ := finite_bounds hs
    (F := cutStep b) (fun j z hz => smooth_step (z := z) (hS j z hz))
  refine ⟨min R e,C,lt_min hR he,hC,fun j => ⟨?_,(h j).mono (min_le_left _ _) le_rfl⟩⟩
  exact fun _ hz => hd' j (cthickening_mono ((min_le_right R e).trans (he' j)) _ hz)

variable {b : Cut r k} {p : Cut.Base ι} {x : ℤ →ᵇ Coords r} {l u : Coords r}
  {μ C K : ℝ}

def samples (b : Cut r k) (p : Cut.Base ι) (x : ℤ →ᵇ Coords r) (l u : Coords r) (ρ : ℝ)
    (j : Fin 3) : Set (Params r × ℝ) :=
  (Cut.visits p x j ∪ ({(p,l),(p,u)} ∩ b.source j)) ×ˢ {ρ}

theorem sample_visit (b : Cut r k) (p : Cut.Base ι) (x : ℤ →ᵇ Coords r) (l u : Coords r)
    (ρ : ℝ) (n : ℤ) : ((p,x n),ρ) ∈ samples b p x l u ρ (Cut.tag n) :=
  ⟨.inl (Cut.mem_visits p x n),rfl⟩

theorem sample_left (h : b.Continued μ C K p x l u) (ρ : ℝ) :
    ((p,l),ρ) ∈ samples b p x l u ρ 0 := ⟨.inr ⟨.inl rfl,h.first.mem⟩,rfl⟩

theorem sample_right (h : b.Continued μ C K p x l u) (ρ : ℝ) :
    ((p,u),ρ) ∈ samples b p x l u ρ 2 := ⟨.inr ⟨.inr rfl,h.last.mem⟩,rfl⟩

theorem sample_bounds (h : b.Continued μ C K p x l u) (ρ : ℝ) :
    ∃ R B : ℝ, 0 < R ∧ 0 < B ∧ ∀ j,
      (∀ z ∈ cthickening R (samples b p x l u ρ j), z.1 ∈ b.source j) ∧
      Bound (samples b p x l u ρ j) R B (cutStep b j) := by
  refine cut_bounds b (S := samples b p x l u ρ) (fun j => ?_) (fun j z hz => ?_)
  · have hf : ({(p,l),(p,u)} : Set (Params r)).Finite :=
      (Set.finite_singleton _).insert _
    exact ((Cut.compact_visits p x j).union (hf.inter_of_left _).isCompact).prod
      isCompact_singleton
  · exact hz.1.elim (fun hv => h.inside j hv) (fun hh => hh.2)

end Kirchhoff.Weights.Coupled
