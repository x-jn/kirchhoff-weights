module

public import Weights.ConePaths
public import Weights.ConeClosure
public import Weights.ConeBound
public import Weights.ConeJet

/-!
# Smooth extension up to the spatial boundary

A common inward cone is assumed only locally at each boundary point.
The local L² classes for all spatial derivatives are smooth in the
relative time parameter. Mixed derivatives are obtained by commuting
the one-sided time derivative with the interior derivatives. The same
construction works at both ends of a closed time interval.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains

open Set Filter
open scoped ContDiff Topology

variable {d : ℕ} {Ω T : Set (Space d)} {J : Set ℝ} {F : ℝ × Space d → ℝ}

namespace Cone

/-- Canonical extension to the spatial closure, with no extension in time. -/
def lifted (Ω : Set (Space d)) (J : Set ℝ) (F : ℝ × Space d → ℝ) :=
  extendFrom (J ×ˢ Ω) F

/-- Candidate derivative, using the continuous extensions of every
coordinate derivative. -/
def liftedDifferential (Ω : Set (Space d)) (J : Set ℝ) (F : ℝ × Space d → ℝ) (p : ℝ × Space d) :=
  combine (lifted Ω J (time J F) p) (fun i => lifted Ω J (coord i F) p)

namespace Family

private theorem dense (h : Family Ω T J F) : J ×ˢ T ⊆ closure (J ×ˢ Ω) := by
  rw [closure_prod_eq]
  exact fun _ hp => ⟨subset_closure hp.1,h.outer hp.2⟩

private theorem sub (h : Family Ω T J F) : J ×ˢ Ω ⊆ J ×ˢ T :=
  fun _ hp => ⟨hp.1,h.inner hp.2⟩

theorem paths (h : Family Ω T J F) {p : ℝ × Space d} (hp : p ∈ J ×ˢ T) :
    LocalPaths (J ×ˢ Ω) p := by
  obtain ⟨t,x⟩ := p
  by_cases hx : x ∈ Ω
  · exact (LocalCone.interior h.isOpen hx).paths (Subset.refl _) h.convex t
  · obtain ⟨U,_,hu,hc,_⟩ := h.patch x ⟨hp.2,hx⟩
    exact hc.paths hu h.convex t

theorem bounded (h : Family Ω T J F) {p : ℝ × Space d} (hp : p ∈ J ×ˢ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in 𝓝[J ×ˢ Ω] p, ‖F q‖ ≤ C := by
  obtain ⟨t,x⟩ := p
  by_cases hx : x ∈ Ω
  · refine ⟨‖F (t,x)‖ + 1,by positivity,?_⟩
    have hf := h.smooth.continuousOn.norm (t,x) ⟨hp.1,hx⟩
    filter_upwards [hf.eventually (gt_mem_nhds (lt_add_one ‖F (t,x)‖))] with q hq
    exact le_of_lt hq
  · obtain ⟨U,_,hu,hc,hl⟩ := h.patch x ⟨hp.2,hx⟩
    exact hc.bounded h.isOpen hu h.smooth hl hp.1

theorem continuous (h : Family Ω T J F) : ContinuousOn (lifted Ω J F) (J ×ˢ T) := by
  unfold lifted
  apply continuousOn_extendFrom h.dense
  intro p hp
  obtain ⟨A,hA,hA'⟩ := h.dt.bounded hp
  have hb := fun i => (h.dx i).bounded hp
  choose B hB hB' using hb
  have hh : ∀ᶠ q in 𝓝[J ×ˢ Ω] p, ∀ i, ‖coord i F q‖ ≤ B i := eventually_all.mpr hB'
  refine (h.paths hp).limit (h.dense hp)
    (D := fun q => combine (time J F q) (fun i => coord i F q)) h.differential
    (C := A * ‖ContinuousLinearMap.fst ℝ ℝ (Space d)‖ + ∑ i, B i * ‖axis i‖)
    (add_nonneg (mul_nonneg hA (norm_nonneg _)) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hB i) (norm_nonneg _))) ?_
  filter_upwards [hA',hh] with q hq hq'
  exact combine_norm hq hq'

theorem agree (h : Family Ω T J F) : EqOn (lifted Ω J F) F (J ×ˢ Ω) :=
  fun _ hp => extendFrom_extends h.smooth.continuousOn _ hp

private theorem field_inside (h : Family Ω T J F) (p : ℝ × Space d) (hp : p ∈ J ×ˢ Ω) :
    HasFDerivWithinAt (lifted Ω J F) (liftedDifferential Ω J F p) (J ×ˢ Ω) p := by
  have he : (fun i => lifted Ω J (coord i F) p) = fun i => coord i F p :=
    funext fun i => (h.dx i).agree hp
  unfold liftedDifferential
  rw [h.dt.agree hp,he]
  exact (h.differential p hp).congr' h.agree hp

theorem field_on (h : Family Ω T J F) {p : ℝ × Space d} (hp : p ∈ J ×ˢ T) :
    HasFDerivWithinAt (lifted Ω J F) (liftedDifferential Ω J F p) (J ×ˢ T) p := by
  have hs : ContDiffOn ℝ (0:ℕ) (liftedDifferential Ω J F) (J ×ˢ T) :=
    smooth_combine (n := 0) (a := lifted Ω J (time J F))
      (b := fun i => lifted Ω J (coord i F))
      (by simpa only [Nat.cast_zero,contDiffOn_zero] using h.dt.continuous)
      (fun i => by simpa only [Nat.cast_zero,contDiffOn_zero] using (h.dx i).continuous)
  exact (h.paths hp).hasFDerivWithinAt h.sub h.dense hp h.continuous hs.continuousOn h.field_inside

theorem lift_smooth (h : Family Ω T J F) : ContDiffOn ℝ ∞ (lifted Ω J F) (J ×ˢ T) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact h.continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro p hp
    rw [insert_eq_of_mem hp]
    refine ⟨_,self_mem_nhdsWithin,by simp,liftedDifferential Ω J F,fun _ hq => h.field_on hq,?_⟩
    exact smooth_combine (n := n) (a := lifted Ω J (time J F))
      (b := fun i => lifted Ω J (coord i F)) (ih h.dt) (fun i => ih (h.dx i))

end Family
end Cone

/-- Smooth spacetime extension to the spatial closure from local inward
cones and smooth L² plots of every ordered spatial derivative. -/
theorem extend_of_cones (hΩ : IsOpen Ω) (hJ : Convex ℝ J) (hJ' : UniqueDiffOn ℝ J)
    (hf : ContDiffOn ℝ ∞ F (J ×ˢ Ω))
    (hcone : ∀ x₀ ∈ frontier Ω, ∃ U, IsOpen U ∧ U ⊆ Ω ∧ LocalCone x₀ Ω U ∧
      ∀ w, L2Plot U J (fun t => partialWord w (fun x => F (t,x)))) :
    ∃ G : ℝ × Space d → ℝ, ContDiffOn ℝ ∞ G (J ×ˢ closure Ω) ∧ EqOn G F (J ×ˢ Ω) := by
  have h := Cone.Family.full hΩ hJ hJ' hf hcone
  exact ⟨_,h.lift_smooth,h.agree⟩

/-- Local version. No assumption is made at any other boundary point. -/
theorem extend_at_cone (hΩ : IsOpen Ω) (hJ : Convex ℝ J) (hJ' : UniqueDiffOn ℝ J)
    (hf : ContDiffOn ℝ ∞ F (J ×ˢ Ω)) {x₀ : Space d} (hx : x₀ ∈ closure Ω)
    {U : Set (Space d)} (ho : IsOpen U) (hu : U ⊆ Ω) (hc : LocalCone x₀ Ω U)
    (hl : ∀ w, L2Plot U J (fun t => partialWord w (fun x => F (t,x)))) :
    ∃ G : ℝ × Space d → ℝ, ContDiffOn ℝ ∞ G (J ×ˢ insert x₀ Ω) ∧ EqOn G F (J ×ˢ Ω) := by
  have h := Cone.Family.point hΩ hJ hJ' hf hx ho hu hc hl
  exact ⟨_,h.lift_smooth,h.agree⟩

end Kirchhoff.Weights.Domains
