module

public import Unified.SelectPlace
public import Unified.RestoreClock

@[expose] public section

/-!
# Signed positions after selecting the waiting count

The coordinate of a point on the new edge is its chronological
offset minus the chosen count. At the common node its two signed
readings have one chronological stamp.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Weights.Phase Stage.Restore

variable {σ : Type} {p K M n : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {r : HalfStay.Route} {e : ℕ → ℕ} {η level : ℝ}
    {U : Label → ℕ → Op} {T : ℕ → Label → ℕ → Op}

omit [NeZero p] in
theorem Selected.centers
    (h : Selected r c.short c.long e K M U T η level n)
    (hc : c.out = Weights.Phase.outgoing c.short c.long (schedule c.short c.long e M n)) :
    c.out M = n ∧ c.center M = middle c.short c.long e M ∧
      c.N = middle c.short c.long e M+n+1+minimum c.short c.long (M+1) := by
  refine ⟨?_,?_,?_⟩
  · rw [hc,h.count]
  · rw [Clock.center,hc,← common_middle,h.middles _ le_rfl]
  rw [Clock.N,Clock.center,hc,update e h.mem]
  exact h.clock.2

theorem Selected.stamp
    (h : Selected r c.short c.long e K M U T η level n)
    (hc : c.out = Weights.Phase.outgoing c.short c.long (schedule c.short c.long e M n))
    (i : c.Time (Fin.last M)) :
    let j := (i.val+(n:ℤ)).toNat
    c.stamp (Fin.last M) i = middle c.short c.long e M+j ∧
      (j:ℤ)-n = i.val ∧ j ≤ n+1+minimum c.short c.long (M+1) := by
  intro j
  obtain ⟨hn,hm,hend⟩ := h.centers hc
  have he : c.stamp (Fin.last M) i = middle c.short c.long e M+j := by
    rw [c.stamp_eq]
    exact congrArg₂ Nat.add hm (congrArg (fun k : ℕ => (i.val+(k:ℤ)).toNat) hn)
  have hl : -(n:ℤ) ≤ i.val := by
    rw [← hn]
    exact i.property.1
  have hu := c.stamp_le (Fin.last M) i
  rw [he,hend] at hu
  exact ⟨he,by unfold j; omega,by omega⟩

theorem Selected.prefix
    (h : Selected r c.short c.long e K M U T η level n)
    (hc : c.out = Weights.Phase.outgoing c.short c.long (schedule c.short c.long e M n))
    {d : Fin (M+1)} (hd : d.val < M) (i : c.Time d)
    (hi : c.stamp d i < c.center (d.val+1)) (l : Label) :
    T n l (c.stamp d i) = U l (c.stamp d i) := by
  apply h.old
  rw [← (h.centers hc).2.1]
  exact hi.trans_le (c.strict.monotone hd)

end Kirchhoff.Unified.Select
