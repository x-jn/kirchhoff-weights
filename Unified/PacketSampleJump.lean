module

public import Unified.PacketSampleSource
public import Unified.RestoreRoles
public import Weights.ClusterTrim

@[expose] public section

/-!
# Parameter jump at a switch with a common packet state

The corrected energy can be written as the central active kinetic
energy plus half the difference of squared stiffnesses. The total
stiffness is common to the two readings. Consequently the only
changes are sums over the active labels which enter or leave.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open MeasureTheory Set Cascade Weights.Cluster Finset

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}

open Bootstrap
open Damping.Arcs (amp_le mass le_amp_fst le_amp_snd)

theorem packetActive_eq (e : Fin M) : packetActive e = retained M (activeAt e.val) := by
  ext j
  rw [mem_packetActive,mem_retained]

private theorem jumps {q q' : ℝ × ℝ} {h x y v w δ Z : ℝ}
    (hx : q.1 + x = h) (hy : q'.1 + y = h)
    (hv : q.2 = v + Weights.Cluster.potential q.1 x)
    (hw : q'.2 = w + Weights.Cluster.potential q'.1 y)
    (h₁ : |q.1| ≤ Z) (h₂ : |q'.1| ≤ Z)
    (hx' : |x-y| ≤ δ) (hv' : |v-w| ≤ δ) :
    dist q q' ≤ (1+Z)*δ := by
  have hz := (abs_nonneg _).trans h₁
  have hδ := (abs_nonneg _).trans hx'
  have hp : |q.1-q'.1| ≤ δ := by
    rw [show q.1-q'.1 = -(x-y) by linarith only [hx,hy],abs_neg]
    exact hx'
  have hn : |(q.1+q'.1)/2| ≤ Z := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact (abs_add_le ..).trans (by linarith only [h₁,h₂])
  have he : q.2-q'.2 = v-w - (q.1+q'.1)/2*(q.1-q'.1) := by
    rw [hv,hw,show x = h-q.1 by linarith only [hx],show y = h-q'.1 by linarith only [hy]]
    unfold Weights.Cluster.potential
    ring
  rw [dist_eq_norm]
  apply amp_le
  · exact hp.trans (le_mul_of_one_le_left hδ (le_add_of_nonneg_right hz))
  · change |q.2-q'.2| ≤ _
    rw [he]
    exact (abs_sub ..).trans ((add_le_add hv'
      ((abs_mul ..).trans_le (mul_le_mul hn hp (abs_nonneg _) hz))).trans_eq (by ring))

namespace PacketSystem

variable {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    (g : c.PacketSystem D r ν) (z : c.Path) (κ : ℕ → Packets D r → ℝ)

theorem source_jump (e f : Fin M) (hef : f.val = e.val+1)
    (i : c.Time e) (j : c.Time f) (ht : c.stamp e i = c.stamp f j)
    {Z d : ℝ} (h₁ : |(g.sourceParams z κ e i).1| ≤ Z)
    (h₂ : |(g.sourceParams z κ f j).1| ≤ Z)
    (ho : ∀ l ∈ activeAt e.val \ activeAt f.val,
      ‖byLabel (g.point z κ (c.stamp e i)) l‖ ≤ d)
    (hi : ∀ l ∈ activeAt f.val \ activeAt e.val,
      ‖byLabel (g.point z κ (c.stamp e i)) l‖ ≤ d) :
    dist (g.sourceParams z κ e i) (g.sourceParams z κ f j) ≤
      (1+Z) * ((2:ℕ)*d^2) := by
  let b := g.point z κ (c.stamp e i)
  let X (l : Label) (_ : ℝ) := (byLabel b l).1
  let V (l : Label) (_ : ℝ) := (byLabel b l).2
  have hA : (activeAt e.val \ activeAt f.val).card ≤ 2 := by
    refine (Finset.card_le_card (show activeAt e.val \ activeAt f.val ⊆ supportAt e.val from ?_)).trans_eq
      (support_card _)
    intro l hl
    simp only [hef,Finset.mem_sdiff,activeAt,Finset.mem_union] at hl
    tauto
  have hB : (activeAt f.val \ activeAt e.val).card ≤ 2 := by
    refine (Finset.card_le_card (show activeAt f.val \ activeAt e.val ⊆ supportAt (f.val+1) from ?_)).trans_eq
      (support_card _)
    intro l hl
    simp only [hef,Finset.mem_sdiff,activeAt,Finset.mem_union] at hl
    rw [hef]
    tauto
  have hX (k : Fin M) : activeX (packetActive k) b = mass (activeAt k.val) X 0 := by
    rw [packetActive_eq]
    exact retained_sum (active_subset k.isLt) (fun j _ => by simp [X])
  have hV (k : Fin M) : activeV (packetActive k) b = mass (activeAt k.val) V 0 := by
    rw [packetActive_eq]
    exact retained_sum (active_subset k.isLt) (fun j _ => by simp [V])
  unfold sourceParams at h₁ h₂ ⊢
  rw [← ht] at h₂ ⊢
  refine jumps (parameters_coefficient ν _ _ _ _) (parameters_coefficient ν _ _ _ _)
    (parameters_energy ν _ _ _ _) (parameters_energy ν _ _ _ _) h₁ h₂ ?_ ?_
  · rw [hX e,hX f]
    exact mass_role_change hA hB
      (fun l hl => (le_amp_fst _ _).trans (ho l hl))
      (fun l hl => (le_amp_fst _ _).trans (hi l hl))
  · rw [hV e,hV f]
    exact mass_role_change hA hB
      (fun l hl => (le_amp_snd _ _).trans (ho l hl))
      (fun l hl => (le_amp_snd _ _).trans (hi l hl))

end PacketSystem
end Kirchhoff.Unified.Stage.Restore.Clock
