module

public import Unified.SelectScale

@[expose] public section

/-!
# Factor boxes for a common continuation chart

The inner interval is chosen before the band width or the period.
The four entries of every selected edge stay in the same ball about
one. A uniform displacement of the physical frequencies is then
allowed at every generation.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Factors Cascade.MarkTemplates Weights.Coupled Filter Metric Set
open scoped Topology

variable {a f g β E δ D R lo hi : ℝ} {p K : ℕ} [NeZero p]
    {V : Set Key} {y : Key → Pair} {T : Key → ℝ}
    {P : CutAssembly.System a f g β E y T} {z : Param p} {w : Label → ℝ}

theorem inner_box (h : CutBox P V lo hi) {X : Set ℝ} (hX : X ∈ 𝓝 (1:ℝ))
    (hd : 0 < δ) :
    ∃ l u : ℝ, CutBox P V l u ∧ Icc l u ⊆ X ∧ Icc l u ⊆ closedBall 1 (δ/2) ∧
      Icc l u ⊆ Ioo lo hi ∧ ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, x*y ∈ Ioo lo hi := by
  obtain ⟨l,u,h',hx,hl,hm⟩ := h.inner (inter_mem hX (closedBall_mem_nhds 1 (half_pos hd)))
  exact ⟨l,u,h',hx.trans inter_subset_left,hx.trans inter_subset_right,hl,hm⟩

theorem factor_ball {b : Values p} (hd : 0 ≤ δ)
    (hb : b ∈ box lo hi) (h : Icc lo hi ⊆ closedBall 1 δ) (j : ℕ) :
    Profile.factors b j ∈ closedBall (1 : Profile.Quad) δ := by
  rw [mem_closedBall,dist_pi_le_iff hd]
  intro i
  exact mem_closedBall.mp (h (quad_mem (fun t => Ioo_subset_Icc_self (hb t)) j i))

def actualQuad (a f g : ℝ) (w : Label → ℝ) (R : ℝ) (M : ℕ) :=
  Profile.factors (Profile.finiteView (M+2) (displacedFactor R a f g w)) (M/4)

theorem actual_edge (ha : 0 < a) (hf : 0 < f) (hfg : f < g)
    (hR : 0 < R) (w : Label → ℝ) (M : ℕ) :
    Profile.data (scaled w R a) M =
      Profile.template a f g (Fin.ofNat 4 M) (actualQuad a f g w R M) :=
  (displaced_data ha hf hfg hR w M).trans (Profile.edge_eq ha ..)

theorem actual_quad (hz : Chosen (piecesOf P) a f g lo hi K z)
    (hd : 0 < δ) (h : Icc lo hi ⊆ closedBall 1 (δ/2)) :
    ∀ᶠ R : ℝ in atTop, ∀ w : Label → ℝ, (∀ i, |w i - R * Ω a f g (factors z) i| ≤ D) →
      ∀ M, actualQuad a f g w R M ∈ closedBall (1 : Profile.Quad) δ := by
  have hf := hz.lower
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (D/((δ/2)*f))]
    with R hR hr w hw M
  have hm : D / (R*f) ≤ δ/2 := by
    apply (div_le_iff₀ (mul_pos hR hf)).mpr
    exact ((div_le_iff₀ (by positivity : 0 < δ/2*f)).mp hr).trans_eq (by ring)
  have hh (i : Label) : dist (displacedFactor R a f g w i) 1 ≤ δ := by
    have h₁ := (displaced_factor_dist hz.grows.le hz.lower hz.ordered hR
      (factors z) w i (hw i)).trans hm
    have h₂ := mem_closedBall.mp (h (Ioo_subset_Icc_self (hz.box_mem (slot p i))))
    exact (dist_triangle _ _ _).trans ((add_le_add h₁ h₂).trans_eq (add_halves δ))
  rw [mem_closedBall,dist_pi_le_iff hd.le]
  intro j
  unfold actualQuad Profile.factors Profile.finiteView
  fin_cases j <;> exact hh _

end Kirchhoff.Unified.Select
