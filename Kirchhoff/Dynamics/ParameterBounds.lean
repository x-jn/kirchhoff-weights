module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform estimates for a smooth finite family of maps

Fix a parameter and a compact set for each member of the family.
On a common positive neighbourhood, the maps and their first three
derivatives in the state variable are bounded and Lipschitz jointly in
the parameter and state. The last estimates separate the effect of a
parameter perturbation from the Taylor remainder in the state.
-/

noncomputable section

open Filter Set Metric
open scoped Topology ContDiff
namespace Kirchhoff.ParameterBounds

variable {P X Y Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {r r' C C' : ℝ}

/-- A single constant bounds both the norm and the Lipschitz constant on a closed
neighbourhood of the compact set. Smoothness is recorded on the neighbourhood. -/
structure Bound (K : Set X) (r C : ℝ) (f : X → Y) : Prop where
  smooth : ∀ w ∈ cthickening r K, ContDiffAt ℝ 1 f w
  size : ∀ w ∈ cthickening r K, ‖f w‖ ≤ C
  change : ∀ w ∈ cthickening r K, ∀ u ∈ cthickening r K,
    ‖f w - f u‖ ≤ C * ‖w - u‖

namespace Bound

variable {K : Set X}

theorem mono {f : X → Y} (h : Bound K r C f) (hr : r' ≤ r) (hC : C ≤ C') :
    Bound K r' C' f := by
  have he := cthickening_mono hr K
  exact ⟨fun w hw => h.smooth w (he hw), fun w hw => (h.size w (he hw)).trans hC,
    fun w hw u hu => (h.change w (he hw) u (he hu)).trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _))⟩

theorem fst {f : X → Y × Z} (h : Bound K r C f) : Bound K r C (fun w => (f w).1) :=
  ⟨fun w hw => (h.smooth w hw).fst,
   fun w hw => (norm_fst_le _).trans (h.size w hw),
   fun w hw u hu => (norm_fst_le (f w - f u)).trans (h.change w hw u hu)⟩

theorem snd {f : X → Y × Z} (h : Bound K r C f) : Bound K r C (fun w => (f w).2) :=
  ⟨fun w hw => (h.smooth w hw).snd,
   fun w hw => (norm_snd_le _).trans (h.size w hw),
   fun w hw u hu => (norm_snd_le (f w - f u)).trans (h.change w hw u hu)⟩

end Bound

/-- Pass from pointwise smoothness at a compact set to a positive uniform radius. -/
theorem compact_bound [ProperSpace X] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ Bound K r C f := by
  have ho : IsOpen {w | ContDiffAt ℝ 1 f w} :=
    isOpen_iff_mem_nhds.mpr fun w hw =>
      ContDiffAt.eventually (f := f) (n := 1) (x := w) hw (by simp)
  obtain ⟨r, hr, hs⟩ := hK.exists_cthickening_subset_open ho
    (fun w hw => show ContDiffAt ℝ 1 f w from (hf w hw).of_le (by simp))
  have hc : ∀ w ∈ cthickening r K, ContDiffAt ℝ 1 f w := fun _ hw => hs hw
  have ht : IsCompact (cthickening r K) := hK.cthickening
  have hl : LocallyLipschitzOn (cthickening r K) f := by
    intro w hw
    obtain ⟨C, s, hws, hC⟩ := (hc w hw).exists_lipschitzOnWith
    exact ⟨C, s, mem_nhdsWithin_of_mem_nhds hws, hC⟩
  obtain ⟨L, hL⟩ := hl.exists_lipschitzOnWith_of_compact ht
  obtain ⟨B, hB⟩ := ht.exists_bound_of_continuousOn hl.continuousOn
  refine ⟨r, max 1 (max B L), hr, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    hc, fun w hw => (hB w hw).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro w hw u hu
  have h := hL.dist_le_mul w hw u hu
  rw [dist_eq_norm, dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
    (norm_nonneg _))

variable {ι : Type*} [Finite ι]

theorem finite_bounds [ProperSpace X] {K : ι → Set X} (hK : ∀ i, IsCompact (K i))
    {F : ι → X → Y} (hf : ∀ i, ∀ x ∈ K i, ContDiffAt ℝ ∞ (F i) x) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ i, Bound (K i) r C (F i) := by
  choose r C hr _ h using fun i => compact_bound (hK i) (hf i)
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, s < r i :=
    eventually_all.mpr fun i => (gt_mem_nhds (hr i)).filter_mono nhdsWithin_le_nhds
  have hlarge : ∀ᶠ D in atTop, ∀ i, C i ≤ D :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  obtain ⟨s, hs, he⟩ := (eventually_mem_nhdsWithin.and hsmall).exists
  obtain ⟨D, hD, hd⟩ := ((eventually_gt_atTop 0).and hlarge).exists
  exact ⟨s, D, hs, hD, fun i => (h i).mono (he i).le (hd i)⟩

/-- State derivative, keeping the parameter fixed. -/
def D (F : P → X → Y) (p : P) := fderiv ℝ (F p)

theorem smooth_D {F : P → X → Y} {w : P × X}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry F) w) :
    ContDiffAt ℝ ∞ (Function.uncurry (D F)) w := by
  have h : ContDiffAt ℝ ∞ (Function.uncurry (fun q : P × X => F q.1)) (w, w.2) :=
    hf.comp (w, w.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact h.fderiv contDiffAt_snd (by simp)

/-- The inequalities hold on a joint neighbourhood of a compact set, with the same constants
for the value and every state derivative up to order three. -/
structure Bounds (p₀ : P) (K : Set X) (r C : ℝ) (F : P → X → Y) : Prop where
  value : Bound ({p₀} ×ˢ K) r C (Function.uncurry F)
  first : Bound ({p₀} ×ˢ K) r C (Function.uncurry (D F))
  second : Bound ({p₀} ×ˢ K) r C (Function.uncurry (D (D F)))
  third : Bound ({p₀} ×ˢ K) r C (Function.uncurry (D (D (D F))))

theorem Bounds.mono {p₀ : P} {K : Set X} {F : P → X → Y}
    (h : Bounds p₀ K r C F) (hr : r' ≤ r) (hC : C ≤ C') : Bounds p₀ K r' C' F :=
  ⟨h.value.mono hr hC, h.first.mono hr hC, h.second.mono hr hC, h.third.mono hr hC⟩

/-- All constants are chosen before any itinerary or later truncation. -/
theorem uniform [ProperSpace P] [ProperSpace X] (p₀ : P) {K : ι → Set X}
    (hK : ∀ i, IsCompact (K i)) {F : ι → P → X → Y}
    (hf : ∀ i, ∀ x ∈ K i, ContDiffAt ℝ ∞ (Function.uncurry (F i)) (p₀, x)) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ i, Bounds p₀ (K i) r C (F i) := by
  let H (i : ι) (w : P × X) :=
    (F i w.1 w.2, D (F i) w.1 w.2, D (D (F i)) w.1 w.2, D (D (D (F i))) w.1 w.2)
  have h (i : ι) : ∀ w ∈ ({p₀} : Set P) ×ˢ K i, ContDiffAt ℝ ∞ (H i) w := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    change p = p₀ at hp
    subst p
    have h₀ := hf i x hx
    have h₁ := smooth_D h₀
    have h₂ := smooth_D h₁
    exact h₀.prodMk (h₁.prodMk (h₂.prodMk (smooth_D h₂)))
  obtain ⟨r, C, hr, hC, hb⟩ := finite_bounds
    (fun i => isCompact_singleton.prod (hK i)) (F := H) h
  exact ⟨r, C, hr, hC, fun i =>
    ⟨(hb i).fst, (hb i).snd.fst, (hb i).snd.snd.fst, (hb i).snd.snd.snd⟩⟩

section Estimates

variable {p₀ p : P} {K : Set X} {x u : X} {F : P → X → Y}

omit [NormedSpace ℝ P] [NormedSpace ℝ X] in
theorem near_pair {w : X} (hx : x ∈ K) (hp : ‖p - p₀‖ ≤ r) (hw : ‖w - x‖ ≤ r) :
    (p, w) ∈ cthickening r (({p₀} : Set P) ×ˢ K) := by
  apply closedBall_subset_cthickening (x := (p₀, x)) (E := ({p₀} : Set P) ×ˢ K) ⟨rfl, hx⟩
  rw [mem_closedBall_iff_norm, Prod.norm_def]
  exact max_le hp hw

theorem Bound.change_at (h : Bound ({p₀} ×ˢ K) r C (Function.uncurry F))
    (hx : x ∈ K) (hp : ‖p - p₀‖ ≤ r) (hu : ‖u‖ ≤ r) :
    ‖F p (x + u) - F p₀ x‖ ≤ C * max ‖p - p₀‖ ‖u‖ := by
  have ha := near_pair (w := x + u) hx hp (by rwa [add_sub_cancel_left])
  have hb : (p₀, x) ∈ cthickening r (({p₀} : Set P) ×ˢ K) :=
    self_subset_cthickening _ ⟨rfl, hx⟩
  simpa only [Function.uncurry_apply_pair, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
    add_sub_cancel_left] using h.change _ ha _ hb

theorem Bound.perturb (h : Bound ({p₀} ×ˢ K) r C (Function.uncurry F))
    (hx : x ∈ K) (hp : ‖p - p₀‖ ≤ r) (hu : ‖u‖ ≤ r) :
    ‖F p (x + u) - F p₀ (x + u)‖ ≤ C * ‖p - p₀‖ := by
  have hr := (norm_nonneg _).trans hp
  have ha := near_pair (w := x + u) hx hp (by rwa [add_sub_cancel_left])
  have hb := near_pair (p := p₀) (p₀ := p₀) (w := x + u) hx
    (show ‖p₀ - p₀‖ ≤ r by simpa using hr) (by rwa [add_sub_cancel_left])
  simpa [Prod.norm_def] using h.change _ ha _ hb

/-- First-order expansion in the state. A uniform Lipschitz bound for the
state derivative controls the error throughout the segment. -/
theorem Bounds.taylor (h : Bounds p₀ K r C F) (hC : 0 ≤ C)
    (hx : x ∈ K) (hu : ‖u‖ ≤ r) :
    ‖F p₀ (x + u) - F p₀ x - fderiv ℝ (F p₀) x u‖ ≤ C * ‖u‖ ^ 2 := by
  have hp : ‖p₀ - p₀‖ ≤ r := by simpa using (norm_nonneg _).trans hu
  have hs (w : X) (hw : w ∈ closedBall x ‖u‖) : DifferentiableAt ℝ (F p₀) w :=
    ((h.value.smooth _ (near_pair hx hp ((mem_closedBall_iff_norm.mp hw).trans hu))).differentiableAt
      one_ne_zero).comp w (hasFDerivAt_prodMk_right p₀ w).differentiableAt
  have hd (w : X) (hw : w ∈ closedBall x ‖u‖) :
      ‖fderiv ℝ (F p₀) w - fderiv ℝ (F p₀) x‖ ≤ C * ‖u‖ := by
    have hdw := mem_closedBall_iff_norm.mp hw
    have hb := h.first.change_at hx hp (hdw.trans hu)
    rw [add_sub_cancel, sub_self, norm_zero, max_eq_right (norm_nonneg _)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hdw hC)
  have hy : x + u ∈ closedBall x ‖u‖ := by simp
  have he := (convex_closedBall x ‖u‖).norm_image_sub_le_of_norm_fderiv_le'
    hs hd (mem_closedBall_self (norm_nonneg _)) hy
  simpa only [add_sub_cancel_left, sq, mul_assoc] using he

/-- Subtract the nominal linear term, allowing an independent parameter change. -/
theorem Bounds.remainder (h : Bounds p₀ K r C F) (hC : 0 ≤ C)
    (hx : x ∈ K) (hp : ‖p - p₀‖ ≤ r) (hu : ‖u‖ ≤ r) :
    ‖F p (x + u) - F p₀ x - fderiv ℝ (F p₀) x u‖ ≤ C * (‖u‖ ^ 2 + ‖p - p₀‖) ∧
    ‖fderiv ℝ (F p) (x + u) - fderiv ℝ (F p₀) x‖ ≤ C * (‖u‖ + ‖p - p₀‖) := by
  constructor
  · rw [show F p (x + u) - F p₀ x - fderiv ℝ (F p₀) x u =
        (F p₀ (x + u) - F p₀ x - fderiv ℝ (F p₀) x u) +
          (F p (x + u) - F p₀ (x + u)) by abel, mul_add]
    exact (norm_add_le _ _).trans (add_le_add (h.taylor hC hx hu) (h.value.perturb hx hp hu))
  · exact (h.first.change_at hx hp hu).trans (mul_le_mul_of_nonneg_left
      (max_le (le_add_of_nonneg_left (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))) hC)

/-- A parameter displacement of size at most `A ε²` changes each derivative
by at most `C A ε²`, even when evaluated slightly away from the reference point. -/
theorem Bounds.quadratic_parameter (h : Bounds p₀ K r C F) (hC : 0 ≤ C)
    {A ε : ℝ} (hx : x ∈ K) (hp : ‖p - p₀‖ ≤ A * ε ^ 2) (hr : A * ε ^ 2 ≤ r)
    (hu : ‖u‖ ≤ r) :
    ‖F p (x + u) - F p₀ (x + u)‖ ≤ C * A * ε ^ 2 ∧
    ‖D F p (x + u) - D F p₀ (x + u)‖ ≤ C * A * ε ^ 2 ∧
    ‖D (D F) p (x + u) - D (D F) p₀ (x + u)‖ ≤ C * A * ε ^ 2 ∧
    ‖D (D (D F)) p (x + u) - D (D (D F)) p₀ (x + u)‖ ≤ C * A * ε ^ 2 := by
  have hb := hp.trans hr
  have hh := mul_le_mul_of_nonneg_left hp hC
  rw [mul_assoc]
  exact ⟨(h.value.perturb hx hb hu).trans hh, (h.first.perturb hx hb hu).trans hh,
    (h.second.perturb hx hb hu).trans hh, (h.third.perturb hx hb hu).trans hh⟩

end Estimates

end Kirchhoff.ParameterBounds
