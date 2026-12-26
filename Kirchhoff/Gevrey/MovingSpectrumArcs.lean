module

public import Kirchhoff.Gevrey.MovingSpectrumHalf
public import Kirchhoff.Gevrey.ClippingComparison

@[expose] public section

/-!
# Pointwise divisor comparisons along a band

For two trials sharing the same list of nominal halves and the same
number of returns on each half, divisor errors are Lipschitz in the raw
transfer errors at the same steps. Concatenation and reversal preserve
the constant, including at flights of arbitrary length.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MovingSpectrum

open Cascade Cascade.BandTransport Cascade.Directions MovingProduct

/-- The comparison is only needed at indices actually used in the band. -/
structure DivisorBound (a b : Arcs) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  count : a.count = b.count
  step : ∀ j < a.count, ‖a.g j - b.g j‖ ≤ C * ‖a.T j - b.T j‖

namespace DivisorBound

variable {a b a' b' : Arcs} {C D ε : ℝ}

theorem empty (hc : 0 ≤ C) : DivisorBound Arcs.empty Arcs.empty C :=
  ⟨hc,rfl,fun j hj => False.elim ((Nat.not_lt_zero j) hj)⟩

theorem single (hc : 0 ≤ C) (A B : Op) : DivisorBound (Arcs.single A) (Arcs.single B) C := by
  refine ⟨hc,rfl,?_⟩
  intro j _
  simp only [Arcs.single, sub_self, norm_zero]
  exact mul_nonneg hc (norm_nonneg _)

theorem reverse (h : DivisorBound a b C) : DivisorBound a.reverse b.reverse C := by
  refine ⟨h.nonneg,h.count,?_⟩
  intro j hj
  change j < a.count at hj
  simp only [Arcs.reverse, reversed, ← h.count, norm_adjugate_sub]
  exact h.step _ (by omega)

theorem append (h : DivisorBound a b C) (h' : DivisorBound a' b' C) :
    DivisorBound (a.append a') (b.append b') C := by
  refine ⟨h.nonneg,congrArg₂ Nat.add h.count h'.count,?_⟩
  intro j hj
  change j < a.count + a'.count at hj
  simp only [Arcs.append, Arcs.splice, ← h.count]
  split
  · exact h.step _ ‹_›
  · exact h'.step _ (by omega)

theorem collect {A B : ℕ → Arcs} {r n : ℕ} (hc : 0 ≤ C)
    (h : ∀ j, r ≤ j → j < r+n → DivisorBound (A j) (B j) C) :
    DivisorBound (Arcs.collect A r n) (Arcs.collect B r n) C := by
  induction n with
  | zero => exact empty hc
  | succ n ih =>
    exact (ih fun j hj hu => h j hj (by omega)).append (h (r+n) (by omega) (by omega))

theorem weight (h : DivisorBound a b C) (he : ∀ j < a.count, ‖a.T j - b.T j‖ ≤ ε) :
    ∀ j < a.count, ‖a.g j - b.g j‖ ≤ C * ε := fun j hj =>
  (h.step j hj).trans (mul_le_mul_of_nonneg_left (he j hj) h.nonneg)

theorem close (h : DivisorBound a b C) (ha : a.Valid) (hb : b.Valid)
    (hA : a.Bounded D) (hB : b.Bounded D) (hp : 0 ≤ ε)
    (he : ∀ j < a.count, ‖a.T j - b.T j‖ ≤ ε) :
    Clipping.Close a.T b.T a.g b.g a.count D ε (C*ε) :=
  ⟨ha.2,hb.2,hA,fun i j hj => hB i j (hj.trans_eq h.count),he,h.weight he,hp,mul_nonneg h.nonneg hp⟩

end DivisorBound

variable {d : HalfStay.Data} {δ C : ℝ} {H G : Half}

theorem Samples.returns (h : Samples d δ C) (hc : H.count = G.count)
    (ha : ∀ j < H.count, ‖H.A j - d.A j‖ ≤ δ)
    (hb : ∀ j < G.count, ‖G.A j - d.A j‖ ≤ δ) :
    DivisorBound (H.returns d) (G.returns d) C := by
  refine ⟨zero_le_one.trans h.one,hc,?_⟩
  intro j hj
  change j < H.count at hj
  have hj' : j < G.count := hj.trans_eq hc
  exact h.half_divisor hj hj' (ha j hj) (hb j hj')

theorem Samples.arcs (h : Samples d δ C) (hc : H.count = G.count)
    (ha : ∀ j < H.count, ‖H.A j - d.A j‖ ≤ δ)
    (hb : ∀ j < G.count, ‖G.A j - d.A j‖ ≤ δ) :
    DivisorBound (H.arcs d) (G.arcs d) C := by
  have ht := h.returns hc ha hb
  unfold Half.arcs
  split
  · exact ht.reverse.append (.single ht.nonneg H.flight G.flight)
  · exact ht

end Kirchhoff.Gevrey.MovingSpectrum
