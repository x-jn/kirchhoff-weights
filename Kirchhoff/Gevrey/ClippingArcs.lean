module

public import Kirchhoff.Gevrey.ClippingPhysical
public import Kirchhoff.Gevrey.FixedArcsClipping

@[expose] public section

/-!
# A capped Brouwer map for a clipped fixed-energy system

The existence step only assumes the one-step slow inequality and
continuous, bounded active corrections satisfying the clamped rows.
All long products below are estimated on actual capped fixed points.
The cutoff and the integer counts are arbitrary but fixed throughout.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.ArcTable.ClippedProblem

open Gluing (Pair)
open Clipping

variable {N K : ℕ} {w : ℕ → ℕ} {e : Label ↪ ℕ}
    {r a β E η l u χ b M : ℝ} {H B F : ℕ → ℝ}
    {P : ClippedProblem N w}

abbrev CappedRun (P : ClippedProblem N w) (e : Label ↪ ℕ) (r a β E χ b : ℝ) (K : ℕ) :=
  {x : Table N w Pair // CappedFixed P.data χ b K (P.transfer e r a β E)
    P.divisors P.direction P.corrected x}

/-- The conditions checked before applying Brouwer. -/
structure WholeBox (e : Label ↪ ℕ) (r a β E χ b : ℝ) (K : ℕ)
    (P : ClippedProblem N w) : Prop where
  nonempty : P.data.box.Nonempty
  positive : ∀ j, 0 < P.data.R j
  unit : ∀ s i, ‖P.direction s i‖ = 1
  time : ∀ s t, Step s t → ContinuousOn (fun x => P.time x s) P.data.box
  corrected : ContinuousOn P.corrected P.data.box
  divisors : ∀ s i j, ContinuousOn (fun x => P.divisors x s i j) P.data.box
  ge_one : ∀ x ∈ P.data.box, ∀ s i j, 1 ≤ P.divisors x s i j
  active : ∀ x ∈ P.data.box, ActiveBounds P.data (P.corrected x)
  selected : ∀ x ∈ P.data.box, ClampedSelected χ b K
    (P.transfer e r a β E x) (P.divisors x) P.direction (P.corrected x)
  slow : ∀ x ∈ P.data.box, Slow P.data (P.transfer e r a β E x)

namespace WholeBox

variable (h : P.WholeBox e r a β E χ b K)

include h

theorem exists_capped (hb : 0 < b) : Nonempty (P.CappedRun e r a β E χ b K) := by
  obtain ⟨x, hx⟩ := exists_fixedEnergy_capped
    (β := β) (E := E) (K := K) (χ := χ)
    (ω := fun i : Mode N => freq (e i.val)) (σ := fun j => r * a^j)
    (time := P.time) (c := P.corrected) (g := P.divisors) (e := P.direction)
    hb h.nonempty h.positive h.time h.corrected h.divisors h.ge_one h.active h.selected h.slow
  exact ⟨⟨x, hx⟩⟩

/-- Every run in the original clipped box also satisfies the extra
radial fixed-point equation. This gives access to estimates proved
only at capped fixed points. -/
def liftRun (x : P.Run e r a β E b K) : P.CappedRun e r a β E χ b K :=
  ⟨x.val, x.property.2.toCappedFixed x.property.1 h.positive
    (h.active _ x.property.1) (h.selected _ x.property.1)⟩

theorem prepared_of_raw (hχ : 0 < χ) (hb : 0 < b) (hr : P.data.R = fixedRadius η H)
    (hraw : ∀ x : P.CappedRun e r a β E χ b K, RawBounds P.data.R b K
      (P.transfer e r a β E x) (P.divisors x) P.direction (P.corrected x))
    (hd : ∀ x : P.CappedRun e r a β E χ b K, WithinClamp χ b K
      (P.transfer e r a β E x) (P.divisors x) P.direction)
    (hc : ∀ x : P.CappedRun e r a β E χ b K, ∀ s t, Step s t →
      FixedStepControl β E l u (fun i => freq (e i.val)) (fun j => r * a^j) x
        (P.corrected x) s t (P.time x s)) :
    P.Prepared e r a η H l u β E b K := by
  obtain ⟨x⟩ := h.exists_capped hb
  refine ⟨⟨⟨x.val, x.property.box, x.property.fixed.toFixed h.positive (hraw x)⟩⟩,
    hr, h.unit, ?_, ?_⟩
  · intro y
    exact (h.liftRun y).property.selected.toSelected hχ (hd (h.liftRun y))
  · intro y
    exact hc (h.liftRun y)

/-- The extra scale and clamp disappear using only upper bounds on
capped fixed points. The later causal step can therefore use the usual
clipped runs at every cutoff. -/
theorem prepared_of_band_far
    (hK : 0 < K) (hχ : 0 < χ) (hb : 0 < b) (hb' : b ≤ 1) (hbM : b ≤ M)
    (hr : P.data.R = fixedRadius η H)
    (hk : ∀ x : P.CappedRun e r a β E χ b K, PrefixBounds K
      (P.transfer e r a β E x) (P.divisors x) M)
    (he : ∀ x : P.CappedRun e r a β E χ b K, ExternalBounds B (P.corrected x))
    (hF : ∀ j, 1 ≤ F j)
    (hf : ∀ x : P.CappedRun e r a β E χ b K,
      FarBounds (w := w) K (P.transfer e r a β E x) F)
    (hs : ∀ j, F j * (2 * (M/b) * B j) ≤ fixedRadius η H j)
    (hd : ∀ x : P.CappedRun e r a β E χ b K,
      DefectBounds K (P.transfer e r a β E x) (P.divisors x) P.direction (χ*b))
    (hc : ∀ x : P.CappedRun e r a β E χ b K, ∀ s t, Step s t →
      FixedStepControl β E l u (fun i => freq (e i.val)) (fun j => r * a^j) x
        (P.corrected x) s t (P.time x s)) :
    P.Prepared e r a η H l u β E b K := by
  refine h.prepared_of_raw hχ hb hr ?_ ?_ hc
  · intro x
    rw [hr]
    exact RawBounds.of_band_far hK hb hbM h.unit (h.ge_one _ x.property.box)
      (fixedTransfer_det β E (fun i => freq (e i.val)) (fun j => r * a^j) P.time x)
      (hk x) (he x) hF (hf x) hs
  · exact fun x => WithinClamp.of_defect hχ hb hb' h.unit (hd x)

end WholeBox

end Kirchhoff.Cascade.Trial.ArcTable.ClippedProblem
