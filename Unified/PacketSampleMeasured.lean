module

public import Unified.PacketSampleAligned
public import Unified.PacketSampleWindow
public import Unified.PacketSampleSigned

@[expose] public section

/-!
# Comparing a stopped arc with a signed reference

The error uses the actual corrected parameter. The ideal gate does
not need to agree with the measured one. Only the zero itself must
belong to the measured window.
-/

noncomputable section
namespace Damping.Transfer.Modal.Row.Regular

open Damping.Arcs Set
open Kirchhoff.Weights.Old (Period)

variable {ι : Type*} [DecidableEq ι] {Q : Set (ℝ × ℝ)} {A : Finset ι}
    {w : Row ι} {H T J n D δ τ d σ m S ε : ℝ}
    {ρ μ : ι → ℝ} {c : ℝ → ℝ} {x v : ι → ℝ → ℝ}

theorem measured_close
    (h : w.Regular Q H T J n D δ) (ha : A = Finset.univ.map w.place) (q : Q)
    (a : Active A (ceiling H) T ρ μ c x v)
    (hit : Hit T τ d σ m (ρ (w.place w.exit)) (x (w.place w.exit)) (v (w.place w.exit)) S)
    (ht : w.time q ∈ Icc (τ-d) (τ+d))
    (hx : x (w.place w.entry) 0 = 0) (hv : 0 ≤ v (w.place w.entry) 0)
    (hq : Damping.Arcs.energy A q.val.1 x v 0 = q.val.2) (he : 0 ≤ ε)
    (hr : ∀ j ∈ A, |ρ j - w.rate j| ≤ ε)
    (hd : ∀ j ∈ A, μ j ≤ ε)
    (hz : ∀ j ∈ A, j ≠ w.place w.entry → deviation x v (w.y q) (w.v q) j ≤ ε)
    (ho : ∀ t ∈ Icc 0 T, |c t - mass A x t - q.val.1| ≤ ε) :
    Period.Close (Period.ofPhysical (extend T c) S)
      (Period.ofPhysical (stiffness A q.val.1 (w.y q)) (w.time q))
      (alignmentPrice (ceiling H) T m * (samplePrice (ceiling H) (2*δ) * ε)) := by
  have b := h.ideal ha q
  have b' := b.ideal_active a.card
  have hw := h.entry q
  have hm := mul_pos two_pos h.positive
  have p := sample_aligned (q := q.val) (u := q.val) a b' b.beta.le
    (b.upper.trans (ceiling_ge b.toWindow.pos.le)) hq (h.energy_eq ha q)
    (active ha w.entry) hx hw.1 hm
    ((hw.2.trans (le_add_of_nonneg_left hv)).trans (le_abs_self _))
    ((dist_self _).trans_le he) hr hd hz ho
  exact window_period p a b' (active ha w.exit) hit ht (h.hit q).zero

end Damping.Transfer.Modal.Row.Regular
