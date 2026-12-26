module

public import Damping.PowersApply
public import Damping.PowersGevrey
public import Damping.PowersString

@[expose] public section

/-!
# Applications of the global criteria to power damping

The results with suffixes "of_global" and "of_positive" exhibit the
particular implication used. The two power ranges use different
hypotheses at the upper endpoint.
-/

noncomputable section

open Set MeasureTheory Real

namespace Damping.Powers

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {ν : Measure Y} {ω : Y → ℝ}
  {m γ : ℝ → ℝ} {u₀ v₀ : Y → E} {δ σ s : ℝ}

/-- For all data in the graph domain the square-root minorant suffices.
The actual damping in the conclusion keeps the original exponent. -/
theorem graph_of_global (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hlt : σ ≤ 1/2)
    (hm : KirchhoffLaw m) (hω : Measurable ω) (hn : ∀ y, 0 ≤ ω y)
    (hd : Local.InDomain ν ω u₀ v₀)
    (hglobal : GlobalProfiles (power δ σ) (fun x => δ * √x) (fun _ => 0) →
      KirchhoffLaw m → Measurable ω → (∀ y, 0 ≤ ω y) →
      Local.InDomain ν ω u₀ v₀ → HasData ν ω (fun _ => 0) u₀ v₀ →
      GloballySolvable ν ω (power δ σ ∘ ω) m u₀ v₀) :
    GloballySolvable ν ω (power δ σ ∘ ω) m u₀ v₀ :=
  hglobal (global_profiles hδ hσ hlt) hm hω hn hd
    (zero_data hω.aemeasurable (Filter.Eventually.of_forall hn) hd)

/-- This includes equality at the critical Gevrey order. -/
theorem gevrey_of_positive (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hs : 0 < s) (hsc : s ≤ critical σ) (hm : KirchhoffLaw m)
    (hω : Measurable ω) (hn : ∀ y, 0 ≤ ω y)
    (hu : Gevrey ν ω s u₀) (hv : Gevrey ν ω s v₀)
    (hpos : PositiveCase ν ω (power δ σ) (fun x => x^(1/s)) m u₀ v₀) :
    GloballySolvable ν ω (power δ σ ∘ ω) m u₀ v₀ := by
  obtain ⟨hmu,hu⟩ := (gevrey_iff hω).mp hu
  obtain ⟨hmv,hv⟩ := (gevrey_iff hω).mp hv
  obtain ⟨hD,hr⟩ :=
    gevrey_data hs hω.aemeasurable (Filter.Eventually.of_forall hn) hmu hmv hu hv
  have hw : Weight (fun x : ℝ => x^(1/s)) :=
    ⟨fun _ hx _ _ hxy => rpow_le_rpow (zero_le_one.trans hx) hxy (by positivity),
      fun _ hx => rpow_nonneg (zero_le_one.trans hx) _⟩
  have hI : ¬ Converges (power δ σ) (fun x => x^(1/s)) :=
    fun h => hsc.not_gt ((power_gevrey_iff hδ hσ hlt hs).mp h)
  exact hpos ((regular_iff hδ hσ).mpr (by linarith)) hw hI hm hω hn hD hr

/-- The ordinary string law is uniformly positive and globally Lipschitz. -/
theorem string_law : KirchhoffLaw (fun s => 1 + s) := by
  have h : LipschitzWith 1 (fun s : ℝ => 1 + s) :=
    LipschitzWith.of_dist_le_mul (by intro x y; simp [Real.dist_eq])
  exact ⟨h.locallyLipschitz.locallyLipschitzOn, 1, one_pos,
    fun _ hx => le_add_of_nonneg_right hx⟩

theorem smooth_of_graph_global
    (hglobal : ∀ (u₀ v₀ : ℕ → ℝ),
      Local.InDomain Measure.count (fun n : ℕ => (n : ℝ)) u₀ v₀ →
      GloballySolvable Measure.count (fun n : ℕ => (n : ℝ))
        (fun n : ℕ => γ n) (fun s => 1 + s) u₀ v₀) :
    EverySmoothGlobal γ := by
  intro u₀ v₀ hu0 hv0 hu hv
  obtain ⟨u,v,hs,_⟩ := hglobal u₀ v₀ (smooth_graph hu hv)
  exact ⟨u,v,hu0,hv0,hs⟩

/-- Applied at a zero data weight, the positive theorem requires no
initial bound beyond the spectral graph domain. -/
theorem graph_of_positive (hγ : RegularDamping γ) (hI : ¬ Converges γ (fun _ => 0))
    (hm : KirchhoffLaw m) (hω : Measurable ω) (hn : ∀ y, 0 ≤ ω y)
    (hd : Local.InDomain ν ω u₀ v₀)
    (hpos : PositiveCase ν ω γ (fun _ => 0) m u₀ v₀) :
    GloballySolvable ν ω (γ ∘ ω) m u₀ v₀ := by
  refine hpos hγ ⟨monotoneOn_const, fun _ _ => le_rfl⟩ hI hm hω hn hd ⟨1,one_pos,?_⟩
  simpa only [HasData, mul_zero] using
    zero_data hω.aemeasurable (Filter.Eventually.of_forall hn) hd

end Damping.Powers
