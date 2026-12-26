module

public import Damping.TransferSample
public import Unified.BootstrapPhysical
public import Unified.Trial

@[expose] public section

/-!
# Pointwise deviations on the last edge of an unsolved trial

The selected local clock dominates the pure weight throughout this
edge. The bound is independent of its number of returns.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference (MovingMarks Four)
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Damping.Transfer.Modal (Sample)
open Damping.Waits

variable {p M K : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E δ R α D : ℝ} {U : ℕ → ℝ}
    {V : Set Key} {B : Fin 4 → Return} {v : Key → MarkTemplates.Pair} {d₀ : Key → ℝ}
    {n : MovingMarks β E B V v d₀} {P : CutAssembly.System a f g β E v d₀}
    {X : Four n P} {b : Values p} {Q : Set (ℝ × ℝ)}
    {frame : ∀ j, (P j).b.frame = CutFrame.frame j} {z : c.Path}
    {s : Sample c X b Q}

theorem sample_deviation (hw : Schedule a R U c.short c.long)
    (ha : 0 ≤ α) (hD : 0 ≤ D) (hs : s.z = z)
    (h : Bootstrap.bound c a R α β U 1 z (signedTable c.m b X frame) D)
    (e : Fin (M+1)) {i k : c.Time e} (hi : k.val = i.val+1) :
    (s.model δ).deviation (c.stamp e i) ≤
      radius a R U c.short c.long c.out (c.stamp e i) * D := by
  refine (s.deviations e i k hi).1.trans ?_
  have he : s.refState = Bootstrap.target c β 1 s.z (signedTable c.m b X frame) := rfl
  rw [he,hs]
  have hr := (hw.radius_pos c.out (c.stamp e i)).le
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hr hD)).mpr
  intro j
  exact (h e i j).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hr (UniformInverse.Profile.weight_le ha _ _ _)) hD)

theorem last_weight (a R α : ℝ) (U : ℕ → ℝ) (K : ℕ)
    {i k : c.Time (Fin.last M)} (hi : k.val = i.val+1) :
    let s := c.stamp (Fin.last M) i
    radius a R U c.short c.long c.out s = err U R a (M/4) ∧
      radius a R U c.short c.long c.out s ≤ c.trialWeight a R α U K s := by
  intro u
  have hs : c.center M ≤ u := (c.stamp_mem (Fin.last M) i).1
  have ht : u < c.N := c.stamp_lt hi
  refine ⟨?_,Damping.Extension.radius_le_weight (r := radius a R U c.short c.long c.out)
    hs (delta_pos ..).le⟩
  rw [radius,nodeGen_of_edge c.short c.long c.out (m := M) hs ht]

end Damping.Sparse
