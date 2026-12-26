module

public import Kirchhoff.Gevrey.ClippingArcs
public import Kirchhoff.Gevrey.MeanTransferFixed
public import Kirchhoff.Gevrey.ScaleBox

@[expose] public section

/-!
# Removing the caps on the logarithmic clock

The upper estimates from the two mean-transfer arguments apply along
the realized outward paths of clipped fixed points. The small active
endpoints pay for the normalized prefix bound and for both far costs.
-/

noncomputable section

namespace Kirchhoff

open Cascade Cascade.Trial
open Cascade.Gluing (Pair)
open Gevrey Gevrey.MeanTransfer Filter

variable {B : Box} {K J R N : ℕ} {w : ℕ → ℕ} {p : Pattern B K}
    {x : Table N w Pair} {time : Table N w Pair → Node N w → ℝ}
    {V Z H M χ b : ℝ} {h : Frequencies.Admissible R p.freq}

namespace Cascade.Clipping

def farCost (B : Box) (J l : ℕ) := Real.exp (B.ξ * B.H J l)

theorem farCost_ge_one (B : Box) (J l : ℕ) : 1 ≤ farCost B J l :=
  Scale.one_le_far B J l

theorem outside_band {s : Node N w} {i : Mode N}
    (hi : i.val ∉ activeAt (edge s))
    (hs : stamp s ∉ Set.uIcc (stamp (anchor s i)) (bandEnd K s i)) :
    bandEnd K s i ≤ Path.cut w N ∧
      MeanTransfer.Fixed.Outside w K N i.val.1 (bandEnd K s i) (stamp s) := by
  rw [Set.mem_uIcc] at hs
  by_cases hbefore : edge s < introEdge i.val
  · have hsa : stamp s ≤ stamp (anchor s i) := by
      refine (stamp_range s).2.trans (le_trans ?_ (stamp_range (anchor s i)).1)
      apply (offset_strictMono w).monotone
      rw [(anchor_past hbefore).1]
      exact hbefore
    have hl := mem_allLabels.mp i.property
    have hd : stamp s < bandEnd K s i := by omega
    refine ⟨?_, Or.inl ?_⟩
    · rw [bandEnd, ite_eq_left hbefore]
      apply (offset_strictMono w).monotone
      omega
    · rw [max_eq_left hd.le, bandEnd, ite_eq_left hbefore]
      exact le_rfl
  · rw [mem_active_iff] at hi
    have hafter : removeEdge i.val < edge s := by omega
    have has : stamp (anchor s i) ≤ stamp s := by
      refine (stamp_range (anchor s i)).2.trans (le_trans ?_ (stamp_range s).1)
      apply (offset_strictMono w).monotone
      rw [(anchor_future hafter).1]
      exact hafter
    have hd : bandEnd K s i < stamp s := by omega
    refine ⟨hd.le.trans (stamp_le s), Or.inr ?_⟩
    rw [min_eq_left hd.le, bandEnd, ite_eq_right hbefore]
    exact le_rfl

/-- One threshold works for all terminal labels and truncations. -/
theorem eventual_reserve (B : Box) (M b : ℝ) :
    ∀ᶠ J : ℕ in atTop, ∀ l,
      farCost B J l * (2 * (M/b) * B.rad J l ^ 4) ≤ B.rad J l :=
  Scale.eventually_raw B M b

end Cascade.Clipping

namespace Gevrey.MeanTransfer.Fixed

theorem Uniform.farBounds (hu : Uniform B H Z V K J) (hw : Causal.Window K (B.base J) w)
    (ha : Observed H Z V h time x) :
    Clipping.FarBounds (w := w) K (matrix h time x) (Clipping.farCost B J) := by
  intro s i hi hs
  obtain ⟨hle, hout⟩ := Clipping.outside_band hi hs
  exact hu.move_le hw ha i hle (stamp_le s) hout

theorem Local.slow (ha : Local (Far.activeMax B.a B.U) h time x) (J : ℕ) :
    Clipping.Slow (p.data J R N w) (matrix h time x) := by
  refine Clipping.Slow.of_fixedControl (F := 3 * B.U / 2) B.hβ.1 ha.short
    (fun s t st => ⟨(half_pos B.hd).le.trans (ha.duration s t st).1, (ha.duration s t st).2⟩)
    ?_ ?_ ?_
  · intro s i hi
    have hx : rates (ω h) (σ B R) s i = Frequencies.ρ R p.freq B.a (gen s) i.val := by
      dsimp only [rates, Frequencies.ρ, ω, σ]
      rw [h.freq_embedding]
    rw [hx]
    exact (le_abs_self _).trans
      (h.slow_bound B.ha.le B.hU (p.bounds _).1 (p.bounds _).2 hi.le)
  · intro s i _
    change rates (ω h) (σ B R) s i ≤ Frequencies.ρ R p.freq B.a (gen s) i.val
    dsimp only [rates, Frequencies.ρ, ω, σ]
    rw [h.freq_embedding]
  · exact le_add_of_nonneg_right zero_le_one

end Gevrey.MeanTransfer.Fixed

namespace Cascade.Trial.ArcTable.ClippedProblem.WholeBox

open Clipping

variable {P : ClippedProblem N w}

/-- All passive conclusions needed to pass from the capped fixed points
to the ordinary clipped problem at one cutoff. -/
theorem prepared_of_pattern
    (hu : MeanTransfer.Fixed.Uniform B H Z V K J)
    (hw : Causal.Window K (B.base J) w)
    (hχ : 0 < χ) (hb : 0 < b) (hb' : b ≤ 1) (hbM : b ≤ M)
    (hr : P.data.R = B.rad J)
    (hbox : P.WholeBox h.embedding R B.a B.β B.E χ b K)
    (hs : ∀ l, farCost B J l * (2 * (M/b) * B.rad J l ^ 4) ≤ B.rad J l)
    (he : ∀ x : P.CappedRun h.embedding R B.a B.β B.E χ b K,
      ExternalBounds (fun l => B.rad J l ^ 4) (P.corrected x))
    (ho : ∀ x : P.CappedRun h.embedding R B.a B.β B.E χ b K,
      MeanTransfer.Fixed.Observed H Z V h P.time x)
    (hk : ∀ x : P.CappedRun h.embedding R B.a B.β B.E χ b K, PrefixBounds K
      (MeanTransfer.Fixed.matrix h P.time x) (P.divisors x) M)
    (hd : ∀ x : P.CappedRun h.embedding R B.a B.β B.E χ b K,
      DefectBounds K (MeanTransfer.Fixed.matrix h P.time x) (P.divisors x) P.direction (χ*b))
    (hc : ∀ x : P.CappedRun h.embedding R B.a B.β B.E χ b K, ∀ s t, Step s t →
      FixedStepControl B.β B.E (B.d/2) B.D (MeanTransfer.Fixed.ω h)
        (MeanTransfer.Fixed.σ B R) x (P.corrected x) s t (P.time x s)) :
    P.Prepared h.embedding R B.a B.r (B.H J) (B.d/2) B.D B.β B.E b K :=
  hbox.prepared_of_band_far p.pos hχ hb hb' hbM hr hk he (farCost_ge_one B J)
    (fun x => hu.farBounds hw (ho x)) hs hd hc

end Cascade.Trial.ArcTable.ClippedProblem.WholeBox

end Kirchhoff
