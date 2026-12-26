module

public import Kirchhoff.Gevrey.NecessaryIntegral
public import Kirchhoff.Gevrey.NecessarySplit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# The two frequency splits

The first split forces divergence of the integrated high norm and shows
that the endpoint term in the modified energy is asymptotically negligible.
The second recovers the factor one half and lets the splitting parameter
approach twice the radius.
-/

noncomputable section
namespace Kirchhoff.Necessary.Flow

open Real Set Filter
open scoped Topology

variable {X : Flow} {T s p r A : ℝ}

namespace Bootstrap

theorem powers (hs : 1 < s) :
    0 < 1 + 1 / exponent s ∧ 1 + 1 / exponent s < 2 := by
  have hp : 1 < power s := (lt_div_iff₀ (sub_pos.mpr hs)).mpr (by linarith)
  have hk : 1 < exponent s := by unfold exponent; linarith
  have h := one_div_lt_one_div_of_lt zero_lt_one hk
  have hk' := zero_lt_one.trans hk
  constructor
  · positivity
  · linarith

theorem divergence (h : X.Valid T) (hu : X.Unbounded T) (hp : 0 < p) (hr : 0 < r)
    (hb : ∀ t ∈ Ico 0 T, X.M2 t ≤ X.E * ((|X.b 0| + X.F t)/r)^p + A) :
    Tendsto X.F (𝓝[<] T) atTop := by
  apply tendsto_atTop.mpr
  intro x
  obtain ⟨u, hu', hmu⟩ := hu √(X.E * ((|X.b 0| + |x|)/r)^p + A)
  have hu₁ : x ≤ X.F u := by
    by_contra! hux
    have hu₂ := h.F_nonneg hu'
    have hq : (|X.b 0| + X.F u)/r ≤ (|X.b 0| + |x|)/r :=
      div_le_div_of_nonneg_right (add_le_add_right (hux.le.trans (le_abs_self x)) _) hr.le
    apply hmu.not_ge
    exact Real.sqrt_le_sqrt ((hb u hu').trans <| add_le_add_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hq hp.le) (h.E_pos hu).le) _)
  filter_upwards [Ico_mem_nhdsLT h.positive, Ico_mem_nhdsLT hu'.2] with t ht ht'
  exact hu₁.trans (h.F_mono hu' ht ht'.1)

theorem scaled {F Q : ℝ → ℝ} {l : Filter ℝ} {z d : ℝ}
    (hf : Tendsto F l atTop) (hq : Tendsto (fun t => Q t / F t) l (𝓝 z))
    (hn : ∀ᶠ t in l, 0 ≤ Q t) (hp : 0 < p) (hd : 0 < d) (E A : ℝ) :
    Tendsto (fun t => (E * (Q t / d)^p + A) / (F t)^p) l (𝓝 (E * (z / d)^p)) := by
  have h₀ := ((hq.div_const d).rpow_const (Or.inr hp.le)).const_mul E
  have h₁ := ((tendsto_rpow_atTop hp).comp hf).const_div_atTop A
  have h₂ := h₀.add h₁
  rw [add_zero] at h₂
  apply h₂.congr'
  filter_upwards [hn, hf.eventually (eventually_gt_atTop 0)] with t hqt hft
  change E * (Q t / F t / d)^p + A / (F t)^p = _
  rw [div_right_comm, Real.div_rpow (div_nonneg hqt hd.le) hft.le,
    add_div, mul_div_assoc]

theorem endpoint (h : X.Valid T) (hm : X.ModeBound T)
    (hp : 0 < p) (hp' : p < 2) (hr : 0 < r)
    (hf : Tendsto X.F (𝓝[<] T) atTop)
    (hb : ∀ t ∈ Ico 0 T, X.M2 t ≤ X.E * ((|X.b 0| + X.F t)/r)^p + A) :
    Tendsto (fun t => |X.b t| / X.F t) (𝓝[<] T) (𝓝 0) := by
  have hi : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT h.positive
  have hz := hf.eventually (eventually_gt_atTop 0)
  have hq : Tendsto (fun t => (|X.b 0| + X.F t) / X.F t) (𝓝[<] T) (𝓝 1) := by
    have h₀ := (hf.const_div_atTop |X.b 0|).add_const (1:ℝ)
    rw [zero_add] at h₀
    apply h₀.congr'
    filter_upwards [hz] with t ht
    rw [add_div, div_self ht.ne']
  have h₁ := scaled (Q := fun t => |X.b 0| + X.F t) hf hq
    (hi.mono fun t ht => add_nonneg (abs_nonneg _) (h.F_nonneg ht)) hp hr X.E A
  have h₂ : Tendsto (fun t => X.M2 t / (X.F t)^2) (𝓝[<] T) (𝓝 0) := by
    apply squeeze_zero' _ _ (h₁.div_atTop ((tendsto_rpow_atTop (sub_pos.mpr hp')).comp hf))
    · exact hi.mono fun t ht => div_nonneg (h.nonneg ht) (sq_nonneg _)
    filter_upwards [hi, hz] with t ht hft
    change X.M2 t / (X.F t)^2 ≤ (X.E * ((|X.b 0| + X.F t)/r)^p + A) / (X.F t)^p /
      (X.F t)^((2:ℝ)-p)
    rw [div_div, ← Real.rpow_add hft, add_sub_cancel, Real.rpow_two]
    exact div_le_div_of_nonneg_right (hb _ ht) (sq_nonneg _)
  have h₃ := h₂.sqrt
  rw [Real.sqrt_zero] at h₃
  apply squeeze_zero' _ _ h₃
  · exact hz.mono fun t hft => div_nonneg (abs_nonneg _) hft.le
  filter_upwards [hi, hz] with t ht hft
  rw [Real.sqrt_div (h.nonneg ht), Real.sqrt_sq hft.le]
  exact div_le_div_of_nonneg_right (hm.endpoint t ht) hft.le

theorem choose_split {E c : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hc : E / (4*r)^p < c) :
    ∃ d : ℝ, 0 < d ∧ d < 2*r ∧ E * ((1/2)/d)^p < c := by
  have ht : Tendsto (fun d : ℝ => d) (𝓝[<] (2*r)) (𝓝 (2*r)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hr' : 0 < 2*r := by positivity
  have h₁ := ((tendsto_const_nhds (x := (1/2 : ℝ))).div ht hr'.ne').rpow_const (Or.inr hp.le)
  have h₂ := h₁.const_mul E
  have he : E * ((1/2)/(2*r))^p = E / (4*r)^p := by
    rw [show (1/2 : ℝ) / (2*r) = (4*r)⁻¹ by field_simp; ring, Real.inv_rpow (by positivity),
      div_eq_mul_inv]
  rw [he] at h₂
  have hi : ∀ᶠ d in 𝓝[<] (2*r), d ∈ Ioo 0 (2*r) := Ioo_mem_nhdsLT hr'
  obtain ⟨d, hd, hd'⟩ := (hi.and (h₂.eventually_lt_const hc)).exists
  exact ⟨d, hd.1, hd.2, hd'⟩

theorem sharp_ratio (hf : Tendsto X.F (𝓝[<] T) atTop)
    (hb : Tendsto (fun t => |X.b t| / X.F t) (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun t => ((|X.b 0| + |X.b t| + X.F t) / 2) / X.F t) (𝓝[<] T) (𝓝 (1/2)) := by
  have h₀ := (((hf.const_div_atTop |X.b 0|).add hb).add_const 1).div_const 2
  rw [zero_add, zero_add] at h₀
  apply h₀.congr'
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with t ht
  rw [div_right_comm (_ + _ + _) 2]
  apply congrArg (fun x : ℝ => x/2)
  rw [add_div, add_div, div_self ht.ne']

end Bootstrap

open Bootstrap in
/-- The integrated higher energy diverges. For every strictly larger
constant than the limiting coefficient the differential inequality
holds throughout a terminal interval. -/
theorem Valid.growth (h : X.Valid T) (hs : 1 < s) (hr : 0 < r) (hu : X.Unbounded T)
    (hw : X.Weighted s r) (hm : X.ModeBound T) :
    Tendsto X.F (𝓝[<] T) atTop ∧ ∀ c : ℝ,
      X.E / (4*r)^(1 + 1 / exponent s : ℝ) < c →
      ∀ᶠ t in 𝓝[<] T, X.M2 t ≤ c * (X.F t)^(1 + 1 / exponent s : ℝ) := by
  obtain ⟨hp, hp'⟩ := powers hs
  obtain ⟨A, _, ha⟩ := h.split hs hr hw hr (by linarith)
  have hb (t) (ht : t ∈ Ico 0 T) :
      X.M2 t ≤ X.E * ((|X.b 0| + X.F t)/r)^(1 + 1 / exponent s : ℝ) + A :=
    ha _ _ (add_nonneg (abs_nonneg _) (h.F_nonneg ht)) ht (fun n => hm.coarse n t ht)
  have hf := divergence h hu hp hr hb
  have hq := sharp_ratio hf (endpoint h hm hp hp' hr hf hb)
  refine ⟨hf, fun c hc => ?_⟩
  obtain ⟨d, hd, hdr, hd'⟩ := choose_split hp hr hc
  obtain ⟨B, _, hB⟩ := h.split hs hr hw hd hdr
  let Q := fun t => (|X.b 0| + |X.b t| + X.F t) / 2
  have hQ (t) (ht : t ∈ Ico 0 T) : 0 ≤ Q t := by
    have h₀ := h.F_nonneg ht
    unfold Q
    positivity
  have hi : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT h.positive
  have hl := scaled (Q := Q) hf hq (hi.mono hQ) hp hd X.E B
  filter_upwards [hi, hf.eventually (eventually_gt_atTop 0),
    hl.eventually_lt_const hd'] with t ht hft hlt
  apply le_trans _ ((div_lt_iff₀ (Real.rpow_pos_of_pos hft _)).mp hlt).le
  apply hB _ _ (hQ t ht) ht
  intro n
  rw [show Q t / freq n = (|X.b 0| + |X.b t| + X.F t) / (2 * freq n) by unfold Q; rw [div_div]]
  exact hm.sharp n t ht

#print axioms Valid.growth

end Kirchhoff.Necessary.Flow
