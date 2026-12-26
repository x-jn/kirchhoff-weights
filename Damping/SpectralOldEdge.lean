module

public import Damping.SpectralOldExtend
public import Damping.SpectralOldRate

@[expose] public section

/-!
# One old edge with two independently prescribed inputs

No global trial is used. In particular, the first arc may be
obtained by changing only the active coordinates of a fixed old
section, leaving its passive coordinates and packet errors fixed.
-/

noncomputable section
namespace Kirchhoff.Weights.Cluster.Extension
open Set MeasureTheory
open Damping.Arcs (Hit boost)

variable {ι : Type*} {Ω : ι → Type*}
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
  {I J : Finset ι}
  {β H T d θ δ η m σ t s r : ℝ} (p : Curves Ω) {Z : ℝ → Family Ω I} {Y : ℝ → Family Ω J}
  {A : Finset J} {L κ : J → ℝ} {z : I → Pair} {y : J → Pair}
  {f : Family Ω I} {g : Family Ω J} {low j : J}


theorem lift_close (hIJ : I ⊆ J)
    (h : OnArc (law ν I) β (fun i => p i.val) Z (Icc 0 T))
    (k : OnArc (law ν J) β (fun i => p i.val) Y (Icc 0 T))
    (b : Profile (law ν J) β H T (excess L) (fun i => p i.val))
    (a : ParameterScale (law ν J) H r (fun i => p i.val) L)
    (hz : Z 0 = assemble z f) (hy : Y 0 = assemble y g)
    (he : energy (law ν I) β z f ≤ H) (hu : energy (law ν J) β y g ≤ H)
    (hf : ∀ i : J, ∀ hi : i.val ∈ I, ‖f ⟨_,hi⟩‖ ≤ κ i)
    (hg : ∀ i, ‖g i‖ ≤ κ i)
    (hf' : boost H T * (Damping.Arcs.ceiling H * (4 * initialBudget L κ (base I J z))) ≤ 1)
    (hg' : boost H T * (Damping.Arcs.ceiling H * (4 * initialBudget L κ y)) ≤ 1)
    (hl : low ∈ A) (hj : j ∈ A) (hl₀ : low.val ∈ I) (hj₀ : j.val ∈ I)
    (ha : ∀ i ∈ A, ‖replaceV low (base I J z) 0 i - replaceV low y 0 i‖ ≤ d)
    (hθ : θ^2 = 1) (hδ : 0 < δ)
    (hz' : δ ≤ θ * ((z ⟨_,hl₀⟩).2 + meanV (law ν I) ⟨_,hl₀⟩ f))
    (hy' : 0 ≤ θ * ((y low).2 + meanV (law ν J) low g))
    {q : Ω j.val} (hp : 0 ≤ (p j.val q).2) (hρ : |(p j.val q).1| ≤ η) {τ w : ℝ}
    (ht : Hit T τ w σ m (p j.val q).1
      (fun t => (Z t ⟨_,hj₀⟩ q).1) (fun t => (Z t ⟨_,hj₀⟩ q).2) t)
    (hs : Hit T τ w σ m (p j.val q).1
      (fun t => (Y t j q).1) (fun t => (Y t j q).2) s)
    {E P W : ℝ} (hA : A.card ≤ 3) (hw : 0 ≤ W)
    (hgap : gap ν I J A L κ β d z y f g ≤ (E+P+2)*W) :
    let F := oldRate β H T δ η m E P
    (∀ u ∈ Icc 0 T, |t-s| +
      |rigidity (law ν I) β Z u - rigidity (law ν J) β Y u| ≤ F * W) ∧
    (∀ l ∈ A, ‖base I J z l - y l‖ + ‖lift I J f l - g l‖ ≤ F * W) ∧
    |loss (law ν I) (fun i => p i.val) Z 0 t - loss (law ν J) (fun i => p i.val) Y 0 s| ≤
      r * (F * W) := by
  have hv := lift_output ν p hIJ h k b a hz hy he hu hf hg hf' hg' hl hj hl₀ hj₀ ha hθ hδ
    hz' hy' (q := q) hp hρ ht hs
  have he₀ := (lift_energy (β := β) ν hIJ z f).trans_le he
  have hf₀ (i : J) : ‖lift I J f i‖ ≤ κ i := by
    by_cases hi : i.val ∈ I
    · rw [lift_in _ _ hi]
      exact hf i hi
    rw [lift_out _ _ hi,norm_zero]
    exact (norm_nonneg _).trans (hg i)
  have hz₀ : δ ≤ θ * ((base I J z low).2 + meanV (law ν J) low (lift I J f)) := by
    rw [base_in _ _ hl₀,meanV,lift_in _ _ hl₀]
    exact hz'
  have hΔ : 0 ≤ gap ν I J A L κ β d z y f g :=
    add_nonneg (add_nonneg (abs_nonneg _) ((norm_nonneg _).trans (ha low hl)))
      (passiveGap_nonneg _ _ _ _ _ (fun i => (norm_nonneg _).trans (hg i)) a.one)
  have hb := oldPrice_bound (β := β) (H := H) (T := T) (δ := δ) (η := η) (m := m)
    hA hw hΔ hgap
  refine ⟨?_,?_,?_⟩
  · intro u hu
    refine (add_le_add hv.2.1 (hv.1 u hu)).trans ?_
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_right (oldPrice_arc ..) hΔ).trans hb
  · intro l hla
    have hm := b.initial_pair he₀ hu hf₀ hg a.one
      (initialBudget_le_one b.one b.time a.one hf')
      (initialBudget_le_one b.one b.time a.one hg')
    have hc := initialGap_chart (ν := law ν J) (z := base I J z) (y := y)
      (M := chartMoment H) hl hla ha hθ hδ hz₀ hy' hf₀ hg a.one
      (by unfold chartMoment; positivity) hm β
    rw [chartGap,lift_energy ν hIJ] at hc
    exact hc.trans ((mul_le_mul_of_nonneg_right (oldPrice_mark ..) hΔ).trans hb)
  exact (oldPrice_loss hΔ a.scale ht.mem.1 ht.mem.2 hv.2.1 hv.2.2).trans
    (mul_le_mul_of_nonneg_left hb a.scale)

end Kirchhoff.Weights.Cluster.Extension

