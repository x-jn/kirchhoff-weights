module

public import Weights.ConeUnique

/-!
# Relative spatial coordinate derivatives and their traces
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains

open Set Filter
open scoped Topology ContDiff

variable {d : ℕ} {Ω T : Set (Space d)} {f : Space d → ℝ} {x : Space d}

/-- Differentiate relative to the prescribed spatial set, for example
the closure of the open domain. -/
def partialDWithin (T : Set (Space d)) (i : Fin d) (f : Space d → ℝ) (x : Space d) : ℝ :=
  fderivWithin ℝ f T x (dir i)

theorem partialDWithin_smooth (ht : UniqueDiffOn ℝ T) (hf : ContDiffOn ℝ ∞ f T) (i : Fin d) :
    ContDiffOn ℝ ∞ (partialDWithin T i f) T :=
  (hf.fderivWithin ht (by simp)).clm_apply contDiffOn_const

theorem partialDWithin_eq (ho : IsOpen Ω) (hs : Ω ⊆ T) (hx : x ∈ Ω) (i : Fin d) :
    partialDWithin T i f x = partialD i f x := by
  unfold partialDWithin partialD
  rw [fderivWithin_of_mem_nhds (mem_of_superset (ho.mem_nhds hx) hs)]

theorem partialDWithin_trace (ho : IsOpen Ω) (hs : Ω ⊆ T) (ht : UniqueDiffOn ℝ T)
    (hf : ContDiffOn ℝ ∞ f T) (hx : x ∈ T) (i : Fin d) :
    Tendsto (partialD i f) (𝓝[Ω] x) (𝓝 (partialDWithin T i f x)) := by
  apply (((partialDWithin_smooth ht hf i).continuousOn x hx).mono hs).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact partialDWithin_eq ho hs hy i

end Kirchhoff.Weights.Domains
