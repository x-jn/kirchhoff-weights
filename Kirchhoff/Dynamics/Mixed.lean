module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # The mixed update on a single edge

The two output coordinates belong to different vertices. The first is the
updated horizontal coordinate at the source and the second is the updated
vertical coordinate at the target.
-/

noncomputable section

namespace Kirchhoff.Mixed

/-- Mixed update with the signed inverse scale `s = σ / m`. -/
def update (G : ℝ × ℝ → ℝ × ℝ) (s : ℝ) (z z' : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + s * (z'.1 - (G z).1), (G z).2)

/-- Sign, sizes and the two row tests. -/
structure Bounds (R γ l m b c d σ : ℝ) : Prop where
  radius_pos : 0 < R
  lower_pos : 0 < l
  lower_le : l ≤ m
  sign : |σ| = 1
  b_nonneg : 0 ≤ b
  c_nonneg : 0 ≤ c
  d_nonneg : 0 ≤ d
  rate_nonneg : 0 ≤ γ
  rate_lt : γ < 1
  first : 1 - (l - 1 - b) / m < γ
  second : c + d < γ

/-- The two tests involving the edge image at the origin. -/
structure Centre (R γ l b c d e₁ e₂ : ℝ) : Prop where
  first : (|e₁| / R + 1 + b) / l < γ
  second : |e₂| / R + c + d < γ

variable {R γ l m b c d σ : ℝ} {G : ℝ × ℝ → ℝ × ℝ}

/-- Entrywise tests. Only the first diagonal entry needs a prescribed sign. -/
structure Entries (l m b c d σ a b' c' d' : ℝ) : Prop where
  lower : l ≤ σ * a
  upper : σ * a ≤ m
  right : |b'| ≤ b
  left : |c'| ≤ c
  bottom : |d'| ≤ d

/-- Enclosures of the two columns of the true derivative throughout the box. -/
def Encloses (R l m b c d σ : ℝ) (G : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ z, ‖z‖ ≤ R → ∃ A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), HasFDerivAt G A z ∧
    Entries l m b c d σ (A (1, 0)).1 (A (0, 1)).1 (A (1, 0)).2 (A (0, 1)).2

namespace Bounds

variable (h : Bounds R γ l m b c d σ)
include h

theorem upper_pos : 0 < m := h.lower_pos.trans_le h.lower_le

theorem scale_abs : |σ / m| = 1 / m := by
  rw [abs_div, h.sign, abs_of_pos h.upper_pos]

theorem scale_ne_zero : σ / m ≠ 0 := by
  apply abs_pos.mp
  rw [h.scale_abs]
  exact one_div_pos.mpr h.upper_pos

private theorem first_sum {a b' : ℝ}
    (ha : l ≤ σ * a) (ha' : σ * a ≤ m) (hb : |b'| ≤ b) :
    |1 - σ / m * a| + |σ / m * b'| + |σ / m| ≤ 1 - (l - 1 - b) / m := by
  have h₁ : σ / m * a ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h.upper_pos, one_mul]
    exact ha'
  have h₂ : l / m ≤ σ / m * a := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ha h.upper_pos.le
  have h₃ : 1 / m * |b'| ≤ 1 / m * b :=
    mul_le_mul_of_nonneg_left hb (one_div_pos.mpr h.upper_pos).le
  rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_mul, h.scale_abs]
  calc
    _ ≤ 1 - l / m + 1 / m * b + 1 / m := by linarith
    _ = _ := by ring

/-- The two absolute row sums for the linearized mixed update. -/
theorem rows {a b' c' d' : ℝ}
    (ha : l ≤ σ * a) (ha' : σ * a ≤ m) (hb : |b'| ≤ b)
    (hc : |c'| ≤ c) (hd : |d'| ≤ d) :
    |1 - σ / m * a| + |σ / m * b'| + |σ / m| ≤ γ ∧ |c'| + |d'| ≤ γ :=
  ⟨(h.first_sum ha ha' hb).trans h.first.le, (add_le_add hc hd).trans h.second.le⟩

end Bounds

namespace Encloses

variable (hG : Encloses R l m b c d σ G)

private theorem component (P : (ℝ × ℝ) →L[ℝ] ℝ) (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (x : ℝ × ℝ) :
    P (A x) = P (A (1, 0)) * x.1 + P (A (0, 1)) * x.2 := by
  have e : x = x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  conv =>
    lhs
    rw [e]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

include hG

/-- Scalar mean value theorem on the segment, with all entries of the
intermediate derivative enclosed. Different rows can use different points. -/
private theorem segment (P : (ℝ × ℝ) →L[ℝ] ℝ) {z w : ℝ × ℝ}
    (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ∃ A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      Entries l m b c d σ (A (1, 0)).1 (A (0, 1)).1 (A (1, 0)).2 (A (0, 1)).2 ∧
      P (G z) - P (G w) =
        P (A (1, 0)) * (z.1 - w.1) + P (A (0, 1)) * (z.2 - w.2) := by
  let path : ℝ → ℝ × ℝ := fun t => w + t • (z - w)
  let F : ℝ → ℝ := fun t => P (G (path t))
  have hpath (t : ℝ) : HasDerivAt path (z - w) t := by
    simpa [path] using (((hasDerivAt_id' t).smul_const (z - w)).const_add w)
  have hmem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖path t‖ ≤ R := by
    have hw' : w ∈ Metric.closedBall (0 : ℝ × ℝ) R := by simpa using hw
    have hz' : z ∈ Metric.closedBall (0 : ℝ × ℝ) R := by simpa using hz
    simpa [path] using (convex_closedBall (0 : ℝ × ℝ) R).add_smul_sub_mem hw' hz' ht
  have hd (t : ℝ) (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (hA : HasFDerivAt G A (path t)) :
      HasDerivAt F (P (A (z - w))) t :=
    P.hasFDerivAt.comp_hasDerivAt t (hA.comp_hasDerivAt t (hpath t))
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : DifferentiableAt ℝ F t := by
    obtain ⟨A, hA, _⟩ := hG (path t) (hmem t ht)
    exact (hd t A hA).differentiableAt
  obtain ⟨t, ht, hval⟩ := exists_deriv_eq_slope F zero_lt_one
    (fun u hu => (hdiff u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hdiff u (Set.Ioo_subset_Icc_self hu)).differentiableWithinAt)
  obtain ⟨A, hA, hentries⟩ := hG (path t) (hmem t (Set.Ioo_subset_Icc_self ht))
  refine ⟨A, hentries, ?_⟩
  rw [(hd t A hA).deriv, component P A] at hval
  simpa [F, path, add_sub_cancel] using hval.symm

/-- The difference across the segment is represented by two (possibly
distinct) mean-value rows, each obeying the certified bounds. -/
theorem difference {z w : ℝ × ℝ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ∃ a b' c' d' : ℝ, Entries l m b c d σ a b' c' d' ∧
      (G z).1 - (G w).1 = a * (z.1 - w.1) + b' * (z.2 - w.2) ∧
      (G z).2 - (G w).2 = c' * (z.1 - w.1) + d' * (z.2 - w.2) := by
  obtain ⟨A, ha, he₁⟩ := hG.segment (ContinuousLinearMap.fst ℝ ℝ ℝ) hz hw
  obtain ⟨B, hb, he₂⟩ := hG.segment (ContinuousLinearMap.snd ℝ ℝ ℝ) hz hw
  exact ⟨(A (1, 0)).1, (A (0, 1)).1, (B (1, 0)).2, (B (0, 1)).2,
    ⟨ha.lower, ha.upper, ha.right, hb.left, hb.bottom⟩, he₁, he₂⟩

end Encloses

private theorem component_dist {z w : ℝ × ℝ} {D : ℝ} (h : dist z w ≤ D) :
    |z.1 - w.1| ≤ D ∧ |z.2 - w.2| ≤ D := by
  simpa [Prod.dist_eq, Real.dist_eq] using h

private theorem pair_bound {x y D : ℝ} (a b : ℝ) (hx : |x| ≤ D) (hy : |y| ≤ D) :
    |a * x + b * y| ≤ (|a| + |b|) * D := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

private theorem triple_bound {x y z D : ℝ} (a b c : ℝ)
    (hx : |x| ≤ D) (hy : |y| ≤ D) (hz : |z| ≤ D) :
    |a * x + b * y + c * z| ≤ (|a| + |b| + |c|) * D := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul c, add_mul]
  exact add_le_add (pair_bound a b hx hy)
    (mul_le_mul_of_nonneg_left hz (abs_nonneg _))

namespace Bounds

variable (h : Bounds R γ l m b c d σ)
include h

/-- Retain the individual row bounds when measuring a difference. The first
constant is needed without relaxation to `γ` for the centre test. -/
theorem estimates (hG : Encloses R l m b c d σ G) {z z' w w' : ℝ × ℝ} {D : ℝ}
    (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) (hd : dist z w ≤ D) (hd' : dist z' w' ≤ D) :
    |(update G (σ / m) z z').1 - (update G (σ / m) w w').1| ≤
      (1 - (l - 1 - b) / m) * D ∧
    |(update G (σ / m) z z').2 - (update G (σ / m) w w').2| ≤ (c + d) * D := by
  have hD := dist_nonneg.trans hd
  obtain ⟨hx, hy⟩ := component_dist hd
  have hx' := (component_dist hd').1
  obtain ⟨a, b', c', d', he, he₁, he₂⟩ := hG.difference hz hw
  constructor
  · have hex :
        (update G (σ / m) z z').1 - (update G (σ / m) w w').1 =
          (1 - σ / m * a) * (z.1 - w.1) + (-(σ / m * b')) * (z.2 - w.2) +
            σ / m * (z'.1 - w'.1) := by
      simp only [update]
      linear_combination -(σ / m) * he₁
    rw [hex]
    refine (triple_bound _ _ _ hx hy hx').trans ?_
    rw [abs_neg]
    exact mul_le_mul_of_nonneg_right (h.first_sum he.lower he.upper he.right) hD
  · simp only [update, he₂]
    exact (pair_bound c' d' hx hy).trans
      (mul_le_mul_of_nonneg_right (add_le_add he.left he.bottom) hD)

/-- Lipschitz bound on the mixed update. The second vertex only enters
linearly, so its argument need not stay in the box. -/
theorem distance (hG : Encloses R l m b c d σ G) {z z' w w' : ℝ × ℝ}
    (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    dist (update G (σ / m) z z') (update G (σ / m) w w') ≤
      γ * max (dist z w) (dist z' w') := by
  have hD : 0 ≤ max (dist z w) (dist z' w') := le_max_of_le_left dist_nonneg
  obtain ⟨h₁, h₂⟩ := h.estimates hG hz hw
    (le_max_left (dist z w) (dist z' w')) (le_max_right (dist z w) (dist z' w'))
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (h₁.trans (mul_le_mul_of_nonneg_right h.first.le hD))
    (h₂.trans (mul_le_mul_of_nonneg_right h.second.le hD))

/-- Lipschitz estimate for two pairs of vertices in the box. -/
theorem lipschitz (hG : Encloses R l m b c d σ G)
    (z z' w w' : ℝ × ℝ) (hz : ‖z‖ ≤ R) (_hz' : ‖z'‖ ≤ R)
    (hw : ‖w‖ ≤ R) (_hw' : ‖w'‖ ≤ R) :
    dist (update G (σ / m) z z') (update G (σ / m) w w') ≤
      γ * max (dist z w) (dist z' w') :=
  h.distance hG hz hw

private theorem centre_bounds {e₁ e₂ : ℝ} (he : Centre R γ l b c d e₁ e₂) :
    (1 - (l - 1 - b) / m) * R + 1 / m * |e₁| < R ∧
    (c + d) * R + |e₂| < R := by
  have h₁ := (div_lt_iff₀ h.lower_pos).mp (he.first.trans h.rate_lt)
  have h₁' : |e₁| / R < l - 1 - b := by linarith
  have h₁'' := (div_lt_iff₀ h.radius_pos).mp h₁'
  have h₂ := he.second.trans h.rate_lt
  have h₂' : |e₂| / R < 1 - (c + d) := by linarith
  have h₂'' := (div_lt_iff₀ h.radius_pos).mp h₂'
  constructor
  · calc
      _ = R + (|e₁| - (l - 1 - b) * R) / m := by ring
      _ < R := add_lt_of_neg_right _ (div_neg_of_neg_of_pos (sub_neg.mpr h₁'') h.upper_pos)
  · linarith

/-- The centre tests and derivative enclosures give strict inclusion in the box. -/
theorem inside (hG : Encloses R l m b c d σ G)
    (he : Centre R γ l b c d (G 0).1 (G 0).2)
    (z z' : ℝ × ℝ) (hz : ‖z‖ ≤ R) (hz' : ‖z'‖ ≤ R) :
    ‖update G (σ / m) z z'‖ < R := by
  have h₀ : ‖(0 : ℝ × ℝ)‖ ≤ R := by simpa using h.radius_pos.le
  obtain ⟨h₁, h₂⟩ := h.estimates hG hz h₀ (by simpa using hz : dist z 0 ≤ R)
    (by simpa using hz' : dist z' 0 ≤ R)
  obtain ⟨ht₁, ht₂⟩ := h.centre_bounds he
  have he₁ : |(update G (σ / m) 0 0).1| = 1 / m * |(G 0).1| := by
    simp [update, abs_mul, h.scale_abs]
  have he₂ : |(update G (σ / m) 0 0).2| = |(G 0).2| := rfl
  have add_abs (a b : ℝ) : |a| ≤ |a - b| + |b| := by
    simpa using abs_add_le (a - b) b
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_lt ((add_abs _ _).trans_lt ((add_le_add h₁ he₁.le).trans_lt ht₁))
    ((add_abs _ _).trans_lt ((add_le_add h₂ he₂.le).trans_lt ht₂))

/-- Closed-box version used to iterate the mixed update. -/
theorem maps (hG : Encloses R l m b c d σ G)
    (he : Centre R γ l b c d (G 0).1 (G 0).2)
    (z z' : ℝ × ℝ) (hz : ‖z‖ ≤ R) (hz' : ‖z'‖ ≤ R) :
    ‖update G (σ / m) z z'‖ ≤ R :=
  (h.inside hG he z z' hz hz').le

end Bounds

open Filter Topology

/-- Strict tests leave a common margin for finitely many allowed edges. -/
theorem common_rate {ι : Type*} [Finite ι] (hγ : 0 < γ)
    {l m b c d σ : ι → ℝ} {G : ι → ℝ × ℝ → ℝ × ℝ}
    (hb : ∀ i, Bounds R γ (l i) (m i) (b i) (c i) (d i) (σ i))
    (he : ∀ i, Centre R γ (l i) (b i) (c i) (d i) (G i 0).1 (G i 0).2) :
    ∃ τ, 0 < τ ∧ τ < γ ∧ ∀ i,
      Bounds R τ (l i) (m i) (b i) (c i) (d i) (σ i) ∧
      Centre R τ (l i) (b i) (c i) (d i) (G i 0).1 (G i 0).2 := by
  have below : ∀ᶠ τ in 𝓝[<] γ, τ < γ := self_mem_nhdsWithin
  have above {u : ℝ} (hu : u < γ) : ∀ᶠ τ in 𝓝[<] γ, u < τ :=
    nhdsWithin_le_nhds (lt_mem_nhds hu : Set.Ioi u ∈ 𝓝 γ)
  have all : ∀ᶠ τ in 𝓝[<] γ, ∀ i,
      Bounds R τ (l i) (m i) (b i) (c i) (d i) (σ i) ∧
      Centre R τ (l i) (b i) (c i) (d i) (G i 0).1 (G i 0).2 := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [above hγ, below, above (hb i).first, above (hb i).second,
      above (he i).first, above (he i).second] with τ hτ hτ' h₁ h₂ h₃ h₄
    exact ⟨{ hb i with
        rate_nonneg := hτ.le
        rate_lt := hτ'.trans (hb i).rate_lt
        first := h₁
        second := h₂ }, ⟨h₃, h₄⟩⟩
  exact ((above hγ).and (below.and all)).exists

namespace Bounds

variable (h : Bounds R γ l m b c d σ)
include h

/-- Allow a positive, fixed widening of every derivative enclosure. -/
theorem widen {e₁ e₂ : ℝ} (he : Centre R γ l b c d e₁ e₂) :
    ∃ δ : ℝ, 0 < δ ∧ Bounds R γ (l - δ) (m + δ) (b + δ) (c + δ) (d + δ) σ ∧
      Centre R γ (l - δ) (b + δ) (c + δ) (d + δ) e₁ e₂ := by
  have h₀ : ContinuousAt (fun δ : ℝ => l - δ) 0 := by fun_prop
  have h₁ : ContinuousAt
      (fun δ : ℝ => 1 - (l - δ - 1 - (b + δ)) / (m + δ)) 0 := by
    fun_prop (disch := simpa using h.upper_pos.ne')
  have h₂ : ContinuousAt (fun δ : ℝ => c + δ + (d + δ)) 0 := by fun_prop
  have h₃ : ContinuousAt
      (fun δ : ℝ => (|e₁| / R + 1 + (b + δ)) / (l - δ)) 0 := by
    fun_prop (disch := simpa using h.lower_pos.ne')
  have h₄ : ContinuousAt (fun δ : ℝ => |e₂| / R + (c + δ) + (d + δ)) 0 := by fun_prop
  have all : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧
      Bounds R γ (l - δ) (m + δ) (b + δ) (c + δ) (d + δ) σ ∧
      Centre R γ (l - δ) (b + δ) (c + δ) (d + δ) e₁ e₂ := by
    have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    filter_upwards [hδ,
      (h₀.tendsto.eventually_const_lt (u := 0) (by simpa using h.lower_pos)).filter_mono
        nhdsWithin_le_nhds,
      (h₁.tendsto.eventually_lt_const (u := γ) (by simpa using h.first)).filter_mono
        nhdsWithin_le_nhds,
      (h₂.tendsto.eventually_lt_const (u := γ) (by simpa using h.second)).filter_mono
        nhdsWithin_le_nhds,
      (h₃.tendsto.eventually_lt_const (u := γ) (by simpa using he.first)).filter_mono
        nhdsWithin_le_nhds,
      (h₄.tendsto.eventually_lt_const (u := γ) (by simpa using he.second)).filter_mono
        nhdsWithin_le_nhds] with δ hd hl hfirst hsecond he₁ he₂
    exact ⟨hd, ⟨h.radius_pos, hl, by linarith [h.lower_le], h.sign,
      add_nonneg h.b_nonneg hd.le, add_nonneg h.c_nonneg hd.le, add_nonneg h.d_nonneg hd.le,
      h.rate_nonneg, h.rate_lt, hfirst, hsecond⟩, ⟨he₁, he₂⟩⟩
  exact all.exists

end Bounds

section Persistence

variable {X : Type*} [TopologicalSpace X] {p₀ : X} {F : X → ℝ × ℝ → ℝ × ℝ}

/-- The strict centre tests remain valid at nearby parameters. -/
theorem Centre.eventually (he : Centre R γ l b c d (F p₀ 0).1 (F p₀ 0).2)
    (hf : ContinuousAt (fun p => F p 0) p₀) :
    ∀ᶠ p in 𝓝 p₀, Centre R γ l b c d (F p 0).1 (F p 0).2 := by
  have h₁ := (((hf.fst.abs.div_const R).add_const 1).add_const b).div_const l
  have h₂ := ((hf.snd.abs.div_const R).add_const c).add_const d
  filter_upwards [h₁.tendsto.eventually_lt_const he.first, h₂.tendsto.eventually_lt_const he.second]
    with p hp hq
  exact ⟨hp, hq⟩

/-- A positive signed lower bound for the first pivot excludes the default
derivative of a nondifferentiable function. -/
theorem encloses_of_fderiv (hl : 0 < l)
    (hder : ∀ z, ‖z‖ ≤ R →
      Entries l m b c d σ ((fderiv ℝ G z) (1, 0)).1 ((fderiv ℝ G z) (0, 1)).1
        ((fderiv ℝ G z) (1, 0)).2 ((fderiv ℝ G z) (0, 1)).2) :
    Encloses R l m b c d σ G := by
  intro z hz
  have h := hder z hz
  have hd : DifferentiableAt ℝ G z := by
    by_contra hn
    have hpos := hl.trans_le h.lower
    simp [fderiv_zero_of_not_differentiableAt hn] at hpos
  exact ⟨_, hd.hasFDerivAt, h⟩

/-- Compactness turns pointwise continuity of the derivative in both
variables into a single neighborhood valid throughout the entire rectangle. -/
theorem Encloses.eventually_widen (h : Encloses R l m b c d σ (F p₀))
    {δ : ℝ} (hδ : 0 < δ) (hpos : 0 < l - δ)
    (hd : ∀ z, ‖z‖ ≤ R →
      ContinuousAt (fun p : X × ℝ × ℝ => fderiv ℝ (F p.1) p.2) (p₀, z)) :
    ∀ᶠ p in 𝓝 p₀, Encloses R (l - δ) (m + δ) (b + δ) (c + δ) (d + δ) σ (F p) := by
  let A (p : X × ℝ × ℝ) := fderiv ℝ (F p.1) p.2
  let P (x : X) (z : ℝ × ℝ) :=
    Entries (l - δ) (m + δ) (b + δ) (c + δ) (d + δ) σ
      (A (x, z) (1, 0)).1 (A (x, z) (0, 1)).1 (A (x, z) (1, 0)).2 (A (x, z) (0, 1)).2
  have hp (z : ℝ × ℝ) (hz : z ∈ Metric.closedBall (0 : ℝ × ℝ) R) :
      ∀ᶠ p : X × ℝ × ℝ in 𝓝 (p₀, z), P p.1 p.2 := by
    have hz' : ‖z‖ ≤ R := by simpa using hz
    obtain ⟨B, hB, he⟩ := h z hz'
    have hh : A (p₀, z) = B := hB.fderiv
    rw [← hh] at he
    have hc : ContinuousAt A (p₀, z) := hd z hz'
    have hx := hc.clm_apply (continuousAt_const (y := ((1, 0) : ℝ × ℝ)))
    have hy := hc.clm_apply (continuousAt_const (y := ((0, 1) : ℝ × ℝ)))
    have ha := (hx.fst.const_mul σ).tendsto
    filter_upwards [
      ha.eventually_const_lt ((sub_lt_self l hδ).trans_le he.lower),
      ha.eventually_lt_const (he.upper.trans_lt (lt_add_of_pos_right m hδ)),
      hy.fst.abs.tendsto.eventually_lt_const (he.right.trans_lt (lt_add_of_pos_right b hδ)),
      hx.snd.abs.tendsto.eventually_lt_const (he.left.trans_lt (lt_add_of_pos_right c hδ)),
      hy.snd.abs.tendsto.eventually_lt_const (he.bottom.trans_lt (lt_add_of_pos_right d hδ))]
      with p h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁.le, h₂.le, h₃.le, h₄.le, h₅.le⟩
  filter_upwards [(isCompact_closedBall (0 : ℝ × ℝ) R).eventually_forall_of_forall_eventually
    (P := P) hp] with p hbox
  exact encloses_of_fderiv hpos fun z hz => hbox z (by simpa using hz)

/-- A single set of enlarged constants and the original contraction rate
continue to work at all sufficiently close parameters. -/
theorem Bounds.persist (h : Bounds R γ l m b c d σ)
    (he : Centre R γ l b c d (F p₀ 0).1 (F p₀ 0).2)
    (hG : Encloses R l m b c d σ (F p₀))
    (hf : ContinuousAt (fun p => F p 0) p₀)
    (hd : ∀ z, ‖z‖ ≤ R →
      ContinuousAt (fun p : X × ℝ × ℝ => fderiv ℝ (F p.1) p.2) (p₀, z)) :
    ∃ δ : ℝ, 0 < δ ∧ Bounds R γ (l - δ) (m + δ) (b + δ) (c + δ) (d + δ) σ ∧
      ∀ᶠ p in 𝓝 p₀, Centre R γ (l - δ) (b + δ) (c + δ) (d + δ) (F p 0).1 (F p 0).2 ∧
        Encloses R (l - δ) (m + δ) (b + δ) (c + δ) (d + δ) σ (F p) := by
  obtain ⟨δ, hδ, hb, hc⟩ := h.widen he
  exact ⟨δ, hδ, hb, (hc.eventually hf).and (hG.eventually_widen hδ hb.lower_pos hd)⟩

end Persistence

/-- Uniform robustness for all edges of a finite directed graph. The common
rate lies strictly below the test threshold, and neither the widened
rectangles of derivatives nor the rate depend on the chosen path. -/
theorem finite_persistence {ι : Type*} [Finite ι] {X : Type*} [TopologicalSpace X]
    {p₀ : X} {F : ι → X → ℝ × ℝ → ℝ × ℝ}
    {l m b c d σ : ι → ℝ} (hγ : 0 < γ)
    (hb : ∀ i, Bounds R γ (l i) (m i) (b i) (c i) (d i) (σ i))
    (he : ∀ i,
      Centre R γ (l i) (b i) (c i) (d i) (F i p₀ 0).1 (F i p₀ 0).2)
    (hG : ∀ i, Encloses R (l i) (m i) (b i) (c i) (d i) (σ i) (F i p₀))
    (hf : ∀ i, ContinuousAt (fun p => F i p 0) p₀)
    (hd : ∀ i z, ‖z‖ ≤ R →
      ContinuousAt (fun p : X × ℝ × ℝ => fderiv ℝ (F i p.1) p.2) (p₀, z)) :
    ∃ τ : ℝ, 0 < τ ∧ τ < γ ∧ ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧
      (∀ i, Bounds R τ (l i - δ i) (m i + δ i) (b i + δ i)
        (c i + δ i) (d i + δ i) (σ i)) ∧
      ∀ᶠ p in 𝓝 p₀, ∀ i,
        Centre R τ (l i - δ i) (b i + δ i) (c i + δ i) (d i + δ i)
          (F i p 0).1 (F i p 0).2 ∧
        Encloses R (l i - δ i) (m i + δ i) (b i + δ i)
          (c i + δ i) (d i + δ i) (σ i) (F i p) := by
  obtain ⟨τ, hτ, hτ', ht⟩ := common_rate (G := fun i => F i p₀) hγ hb he
  have hw i := (ht i).1.persist (F := F i) (ht i).2 (hG i) (hf i) (hd i)
  exact ⟨τ, hτ, hτ', fun i => (hw i).choose, fun i => (hw i).choose_spec.1,
    fun i => (hw i).choose_spec.2.1, eventually_all.mpr fun i => (hw i).choose_spec.2.2⟩

end Kirchhoff.Mixed
