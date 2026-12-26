module

public import Unified.PacketFutureRead

@[expose] public section

/-!
# Tame sum for measured packet periods

The change at a switch is charged to the closing reading of the old
edge. At the terminal step both unused parameters repeat the source,
so that no comparison to an unconstructed edge is needed.
-/

noncomputable section
namespace Damping.Transfer.Modal.PacketSample

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference (MovingMarks Four rates)
open Kirchhoff.Weights.Old (Period Readings visitPeriod)
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Cascade.UniformInverse (first last)
open Kirchhoff.Unified.Stage.Bootstrap (pureWeight tameSum index Reading)
open Damping.Sparse Finset

variable {p M : ℕ} [NeZero p] {c : Clock Bool p M}
    {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {v : Key → MarkTemplates.Pair} {d₀ : Key → ℝ}
    {n : MovingMarks β E B V v d₀} {P : CutAssembly.System a f g β E v d₀}
    {X : Four n P} {b : Values p} {Q : Set (ℝ × ℝ)}
    (s : PacketSample c X b Q) {R : ℝ} {U : ℕ → ℝ}

theorem closing_change (e : Fin M) (k : c.Time e) (hk : c.stamp e k < c.N) :
    dist (s.point e k) (s.q (c.stamp e k)) ≤ Bootstrap.change s.params ⟨e,k⟩ := by
  by_cases hi : k.val < (c.m.right e : ℤ)+1
  · let k' := Bootstrap.stepTime c.m e k hi
    rw [s.q_at e (show k'.val = k.val+1 from rfl),dist_self]
    exact change_positive c _ _
  have kl : k = last _ _ :=
    Subtype.ext (le_antisymm k.property.2 (le_of_not_gt hi))
  subst k
  rw [c.stamp_last] at hk ⊢
  have hn : e.val+1 < M := c.strict.lt_iff_lt.mp hk
  let f' : Fin M := ⟨e.val+1,hn⟩
  let j : c.Time f' := first _ _
  have hj : j.val < (c.m.right f' : ℤ)+1 := by
    change -(c.m.left f' : ℤ) < (c.m.right f' : ℤ)+1
    omega
  let j' := Bootstrap.stepTime c.m f' j hj
  have he : s.q (c.center (e.val+1)) = s.point f' j :=
    (congrArg s.q (c.stamp_first f').symm).trans (s.q_at f' (show j'.val = j.val+1 from rfl))
  rw [he]
  simp only [Bootstrap.change,last,lt_self_iff_false,dite_false,dite_eq_left hn]
  exact le_rfl

theorem variation_at (e : Fin M) {i k : c.Time e} (hk : k.val = i.val+1) :
    let j := c.stamp e i
    dist (s.q j) (s.t j) + dist (s.t j) (s.q (j+1)) ≤
      Bootstrap.change s.params ⟨e,i⟩ + Bootstrap.change s.params ⟨e,k⟩ := by
  have hs := c.stamp_succ e hk
  have hj : c.stamp e i+1 ≤ c.N := hs.symm.trans_le (c.stamp_le e k)
  dsimp only
  rcases hj.eq_or_lt with ht|ht
  · have he : s.t (c.stamp e i) = s.q (c.stamp e i) ∧
        s.q (c.stamp e i+1) = s.q (c.stamp e i) :=
      terminal_at c s.point ⟨(β,E),s.nominal⟩ ht
    rw [he.1,he.2,dist_self,zero_add]
    exact add_nonneg (change_positive c _ _) (change_positive c _ _)
  rw [s.q_at e hk,s.t_at e hk ht,← hs,change_step c s.params hk]
  exact add_le_add le_rfl (s.closing_change e k (hs.trans_lt ht))

theorem packet_weight (hw : Schedule a R U c.short c.long)
    (A : ℝ) (Z : ℕ → Period) :
    ∑ j ∈ range c.N, (s.packetRead R A U Z).weight (radius a R U c.short c.long c.out) j ≤
      max 1 A * (2 * tameSum (pureWeight c.m a R U c.short c.long c.out)
        s.params s.Y s.refState) := by
  let u := radius a R U c.short c.long c.out
  let l := s.packetRead R A U Z
  let w (r : Reading c.m) := s.gap r.1 r.2 + u (index r) + Bootstrap.change s.params r
  have hw₀ (r : Reading c.m) : 0 ≤ w r :=
    add_nonneg (add_nonneg (norm_nonneg _) (hw.radius_pos _ _).le) (change_positive c _ _)
  have hsum : ∑ j ∈ range c.N, (s.x j + u j + l.variation j) ≤ 2 * ∑ r, w r := by
    apply charge_steps c w _ hw₀
    intro e i k hk
    rw [s.x_at e hk]
    change s.gap e i + u (c.stamp e i) + (dist (s.q (c.stamp e i)) (s.t (c.stamp e i)) +
        dist (s.t (c.stamp e i)) (s.q (c.stamp e i+1))) ≤
      s.gap e i + u (c.stamp e i) + Bootstrap.change s.params ⟨e,i⟩ +
        (s.gap e k + u (c.stamp e k) + Bootstrap.change s.params ⟨e,k⟩)
    have hk₀ : 0 ≤ s.gap e k := norm_nonneg _
    have hu : 0 ≤ u (c.stamp e k) := (hw.radius_pos _ _).le
    have ht := s.variation_at e hk
    dsimp only at ht
    linarith only [ht,hk₀,hu]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (zero_le_one.trans (le_max_left 1 A)))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  change max 1 A * s.x j + (max 1 A - 1) * u j + u j + l.variation j ≤ _
  have he := le_mul_of_one_le_left (l.variation_nonneg j) (le_max_left 1 A)
  linarith only [he]

end Damping.Transfer.Modal.PacketSample
