module

public import Unified.PacketSampleJump

@[expose] public section

/-!
# Tame switch drift for the measured packet parameters

The two edge labels of a changing role are external coordinates at
the shared node. Their central coordinates are the corresponding
entries of the simultaneous trial, irrespective of the hidden velocity.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open MeasureTheory Set Cascade Weights.Cluster Finset

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}

open Bootstrap Cascade.EdgeTypes Cascade.UniformInverse Weights.Inverse Real Metric

namespace PacketSystem

variable {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    (g : c.PacketSystem D r ν) (z : c.Path) (κ : ℕ → Packets D r → ℝ)

theorem point_external (hz : c.Matches z)
    (e : Fin M) (i : c.Time e) {l : Label}
    (ha : l ∈ activeAt e.val) (hn : l ∉ supportAt (c.mark (c.stamp e i))) :
    ∃ j : c.Axis e, j ≠ I _ ∧ byLabel (g.point z κ (c.stamp e i)) l = z.1 e i j := by
  obtain ⟨j,hj⟩ := c.label_covers e i ha (fun he => hn (he.symm ▸ low_support _))
  refine ⟨j,?_,?_⟩
  · intro h
    subst j
    have he := (kept_internal p c.tag e.val (side i.val)).symm.trans hj
    rw [← c.mark_stamp] at he
    exact hn (he ▸ high_support _)
  rw [← hj]
  have he := active_subset e.isLt (c.label_active e i j)
  exact (byLabel_apply _ (⟨_,he⟩ : support M)).trans (g.point_active z κ hz e i j he)

theorem source_switch {P : Reference c.m EdgeTypes.S (ℝ × ℝ)} {Q : Set (ℝ × ℝ)}
    {w : Fin M → ℤ → ℝ} {A α H Z : ℝ}
    (hz : c.Matches z)
    (he : ExternalSize P I α (H-1) Q)
    (hy : NodeBound c.m I α w (z.1 - evaluate P (g.sourceParams z κ)) A)
    (hsmall : ∀ e (i : c.Time e), w e i.val * A ≤ 1)
    (hq : ∀ e i, g.sourceParams z κ e i ∈ Q)
    (hZ : ∀ e i, |(g.sourceParams z κ e i).1| ≤ Z)
    (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hw : ∀ e f : Fin M, f.val = e.val+1 → c.m.right e ≤ c.m.left f) :
    SwitchDrift (g.sourceParams z κ) α (jumpFactor Z H) := by
  intro e f hef
  have ht : c.stamp e (last _ _) = c.stamp f (first _ _) := by
    rw [c.stamp_last,c.stamp_first,hef]
  have hp : Profile.distance (first (c.m.left f) (c.m.right f)).val = (c.m.left f:ℝ) := by
    change Profile.distance (-(c.m.left f:ℤ)) = _
    simp [Profile.distance]
  have hm : Profile.distance (last (c.m.left e) (c.m.right e)).val = (c.m.right e:ℝ) := by
    change Profile.distance ((c.m.right e:ℤ)+1) = _
    rw [Profile.distance,ite_eq_right (by omega : ¬ (c.m.right e:ℤ)+1 ≤ 0)]
    simp
  refine (g.source_jump z κ e f hef _ _ ht (hZ ..) (hZ ..)
    (d := H * exp (-α * (c.m.right e:ℝ))) ?_ ?_).trans_eq ?_
  · intro l hl
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hl
    have hn' : l ∉ supportAt (c.mark (c.stamp e (last _ _))) := by
      rw [ht,c.stamp_first,c.mark_center]
      exact fun h => hn (Finset.mem_union.mpr (.inl h))
    obtain ⟨j,hj,hx⟩ := g.point_external z κ hz e (last _ _) ha hn'
    rw [hx]
    have h := he.actual hy hsmall hq (last _ _) hj
    rwa [hm] at h
  · intro l hl
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hl
    have hn' : l ∉ supportAt (c.mark (c.stamp f (first _ _))) := by
      rw [c.stamp_first,c.mark_center,hef]
      exact fun h => hn (Finset.mem_union.mpr (.inr h))
    obtain ⟨j,hj,hx⟩ := g.point_external z κ hz f (first _ _) ha hn'
    rw [ht,hx]
    have h := he.actual hy hsmall hq (first _ _) hj
    rw [hp] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Bootstrap.exp_le hα le_rfl (Nat.cast_nonneg _) (Nat.cast_le.mpr (hw _ _ hef))) hH)
  rw [jumpFactor,mul_pow,sq (exp _),← exp_add,
    show -α * (c.m.right e:ℝ) + -α * (c.m.right e:ℝ) =
      -(2*α) * (c.m.right e:ℝ) by ring]
  norm_num
  ring

end PacketSystem
end Kirchhoff.Unified.Stage.Restore.Clock
