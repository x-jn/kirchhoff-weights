module

public import Weights.FactorsChain

@[expose] public section

/-!
# Finite lists and robust hyperbolic margins

The adjacent nonzero values include the flight across a switching
edge, because the outgoing rank-one factor already contains it.
The hyperbolic bound survives any sufficiently small trace error.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.PassiveRoute Cascade.Directions Cascade.BandLimit
open Filter Topology Finset

variable {r : HalfStay.Route} {K : ℕ}

theorem phase_lists (h : Prepared r K) :
    ∃ (S : Finset Op) (scores : Finset ℝ),
      (∀ U ∈ S, Elliptic.Hyp U) ∧
      (∀ U ∈ S, ∀ q : ℚ, Elliptic.tr U ≠ 2 * Real.cos (Real.pi * q)) ∧
      (∀ x ∈ scores, x ≠ 0) ∧
      (∀ i s, s/2 ∈ bands K i → ¬ r.H i (halfMark s) → r.U i (halfMark s) ∈ S) ∧
      (∀ i s, Gap (bands K) r.H i s (s+1) → r.model.w i (s+1) (r.model.v i s) ∈ scores) := by
  classical
  have ht := h.realize.1
  obtain ⟨S,hS,hn,hmem⟩ := ht.elliptic
  obtain ⟨P,_,hP⟩ := ht.hyperbolic
  let v := fun p : (Plane × Row) × (Plane × Row) => p.2.2 p.1.1
  let scores := ((P ×ˢ P).image v).filter (· ≠ 0)
  refine ⟨S,scores,hS,hn,fun _ hx => (mem_filter.mp hx).2,hmem,?_⟩
  intro i s hg
  refine mem_filter.mpr ⟨?_, ht.adjacent i s hg⟩
  have hl := hP i s (hg.covered s le_rfl (by omega)) hg.left
  have hr := hP i (s+1) (hg.covered (s+1) (by omega) le_rfl) hg.right
  exact mem_image.mpr ⟨((r.model.v i s, r.model.w i s),
    (r.model.v i (s+1), r.model.w i (s+1))),mem_product.mpr ⟨hl,hr⟩,rfl⟩

private theorem multiplier_bound {b t μ : ℝ} (hb : 1 ≤ |b|)
    (h : Real.exp (4*μ) + 1 + μ < |t|) (he : |b + b⁻¹ - t| ≤ μ) :
    Real.exp (4*μ) < |b| := by
  have hi : |b⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ hb
  have hu : |t| ≤ |b| + 1 + μ := by
    calc
      _ = |(b+b⁻¹) - (b+b⁻¹-t)| := by ring_nf
      _ ≤ |b+b⁻¹| + |b+b⁻¹-t| := abs_sub _ _
      _ ≤ _ := add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl hi)) he
  linarith

theorem growth_margin (h : Prepared r K) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ i s, s/2 ∈ bands K i → r.H i (halfMark s) →
      Real.exp (4*μ) < |r.multiplier i s| ∧
      ∀ t : ℝ, |t - Elliptic.tr (r.U i (halfMark s))| ≤ μ →
        2 < |t| ∧ ∀ b : ℝ, 1 ≤ |b| → b+b⁻¹ = t → Real.exp (2*μ) < |b| := by
  have hh : ∀ᶠ μ : ℝ in 𝓝 0, ∀ d ∈ r.recorded K,
      d.hyper → Real.exp (4*μ) + 1 + μ < |Elliptic.tr d.U| := by
    apply (eventually_all_finite h.finite).mpr
    intro d hd
    by_cases hp : d.hyper
    · have hc : Continuous (fun μ : ℝ => Real.exp (4*μ) + 1 + μ) := by fun_prop
      have ht : Real.exp (4*0) + 1 + 0 < |Elliptic.tr d.U| := by
        unfold HalfStay.Data.hyper at hp
        norm_num
        exact hp
      exact (hc.tendsto 0).eventually (Iio_mem_nhds ht) |>.mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => (hp h').elim
  have hpos : ∀ᶠ μ : ℝ in 𝓝[>] 0, 0 < μ := eventually_mem_nhdsWithin
  obtain ⟨μ,hμ,hu⟩ := (hpos.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨μ,hμ,?_⟩
  intro i s hs hp
  have htr : Real.exp (4*μ) + 1 + μ < |Elliptic.tr (r.U i (halfMark s))| :=
    hu (r.data i s) ⟨i,s,hs,rfl⟩ hp
  have hm := (h.returns i s hs).fits.hyp hp
  refine ⟨multiplier_bound hm.large.le htr ?_,?_⟩
  · change |(r.data i s).limit.b + (r.data i s).limit.b⁻¹ -
      Elliptic.tr (r.data i s).U| ≤ μ
    rw [hm.trace,sub_self,abs_zero]
    exact hμ.le
  intro t ht
  constructor
  · have h1 := abs_sub_abs_le_abs_sub (Elliptic.tr (r.U i (halfMark s))) t
    rw [abs_sub_comm] at ht
    linarith [Real.one_le_exp (show 0 ≤ 4*μ by positivity)]
  · intro b hb he
    refine lt_trans (Real.exp_lt_exp.mpr (show 2*μ < 4*μ by linarith))
      (multiplier_bound hb htr ?_)
    rwa [he]

end Kirchhoff.Weights.Coupled
