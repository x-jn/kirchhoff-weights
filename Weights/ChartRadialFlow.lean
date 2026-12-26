module

public import Weights.ChartRadialHamilton

/-!
# Smooth geodesic flow near the zero section

Only a germ of the cometric at the chosen point is needed. Compactness of
the time and scaling intervals keeps the trajectories and their rescalings
inside the part of phase space where the cutoff does not change the field.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace Kirchhoff.Weights.Domains.Chart.Characteristics

variable {d : ℕ}

structure Regular (G : Space d → Space d →L[ℝ] Space d) (F : Phase d → Phase d)
    (z : Phase d) : Prop where
  smooth : ContDiffAt ℝ ∞ G z.1
  symm : ∀ u v, ⟪G z.1 u, v⟫ = ⟪u, G z.1 v⟫
  field_eq : F z = Eikonal.field (kinetic G) z

/-- A complete smooth flow with the prescribed Hamiltonian germ. -/
structure Spray (G : Space d → Space d →L[ℝ] Space d) (a : Space d) where
  F : Phase d → Phase d
  Φ : Phase d × ℝ → Phase d
  smooth_F : ContDiff ℝ ∞ F
  smooth : ContDiff ℝ ∞ Φ
  initial : ∀ z, Φ (z,0) = z
  ode : ∀ z t, HasDerivAt (fun r => Φ (z,r)) (F (Φ (z,t))) t
  near : ∀ᶠ z in 𝓝 (a,(0 : Space d)), Regular G F z

variable {G : Space d → Space d →L[ℝ] Space d} {a : Space d}
  {F : Phase d → Phase d} {z : Phase d}

theorem Regular.diff (h : Regular G F z) : DifferentiableAt ℝ (kinetic G) z :=
  (smooth_kinetic h.smooth).differentiableAt (by simp)

theorem Regular.first (h : Regular G F z) : (F z).1 = G z.1 z.2 :=
  congrArg Prod.fst h.field_eq |>.trans (velocity (h.smooth.differentiableAt (by simp)) h.symm)

theorem Regular.euler (h : Regular G F z) : ⟪z.2,(F z).1⟫ = 2 * kinetic G z := by
  rw [h.first, real_inner_comm, kinetic]
  ring

theorem exists_spray {V : Set (Space d)} (ho : IsOpen V) (ha : a ∈ V)
    (hg : ContDiffOn ℝ ∞ G V)
    (hs : ∀ x ∈ V, ∀ u v, ⟪G x u, v⟫ = ⟪u, G x v⟫) : Nonempty (Spray G a) := by
  have hb : ∀ᶠ z in 𝓝 (a,(0 : Space d)), z.1 ∈ V :=
    continuous_fst.continuousAt.eventually (ho.eventually_mem ha)
  have hnear : ∀ᶠ z in 𝓝 (a,(0 : Space d)), ContDiffAt ℝ ∞ G z.1 :=
    hb.mono fun _ hz => hg.contDiffAt (ho.mem_nhds hz)
  obtain ⟨F, Φ, he, hF, hφ, hzero, hd⟩ := Eikonal.exists_smooth_flow
    (F := Eikonal.field (kinetic G)) (a := (a,0))
    (hnear.mono fun _ h => Eikonal.smooth_field (smooth_kinetic h))
  refine ⟨⟨F,Φ,hF,hφ,hzero,hd,?_⟩⟩
  filter_upwards [hb, hnear, he] with z hz h heq
  exact ⟨h, hs _ hz, heq⟩

namespace Spray

variable (S : Spray G a)

theorem stationary (x : Space d) (h : Regular G S.F (x,0)) (t : ℝ) :
    S.Φ ((x,0),t) = (x,0) := by
  have hrest : S.F (x,0) = 0 :=
    h.field_eq.trans (field_rest (h.smooth.differentiableAt (by simp)) h.symm)
  have hc (s : ℝ) (_ : s ∈ (univ : Set ℝ)) :
      HasDerivAt (fun _ : ℝ => (x,(0 : Space d))) (S.F (x,0)) s := by
    rw [hrest]
    exact hasDerivAt_const _ _
  exact Modal.eqOn_of_locallyLipschitz
    (S.smooth_F.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz ordConnected_univ
    (fun s _ => S.ode (x,0) s) hc (mem_univ 0) (S.initial _) (mem_univ t)

theorem tube {P : Phase d → Prop} (h : ∀ᶠ z in 𝓝 (a,(0 : Space d)), P z) :
    ∀ᶠ z in 𝓝 (a,(0 : Space d)), ∀ t ∈ Icc (-2 : ℝ) 2, ∀ r ∈ Icc (-2 : ℝ) 2,
      P (scale r (S.Φ (z,t))) := by
  let K := Icc (-2 : ℝ) 2
  let A : Phase d × (ℝ × ℝ) → Phase d := fun w => scale w.2.2 (S.Φ (w.1,w.2.1))
  have hc : Continuous A := by
    have hφ := S.smooth.continuous.comp
      ((continuous_fst (X := Phase d) (Y := ℝ × ℝ)).prodMk continuous_snd.fst)
    exact hφ.fst.prodMk (continuous_snd.snd.smul hφ.snd)
  obtain ⟨W, hw, ho, ha⟩ := mem_nhds_iff.mp h
  have hk : IsCompact K := isCompact_Icc
  have hm : {(a,(0 : Space d))} ×ˢ (K ×ˢ K) ⊆ A ⁻¹' W := by
    rintro ⟨z,t,r⟩ ⟨hz,_⟩
    have hza : z = (a,0) := hz
    change scale r (S.Φ (z,t)) ∈ W
    rw [hza, S.stationary a S.near.self_of_nhds t, scale_apply, smul_zero]
    exact ha
  obtain ⟨U, B, hu, _, hau, hkb, hub⟩ := generalized_tube_lemma isCompact_singleton
    (hk.prod hk) (ho.preimage hc) hm
  filter_upwards [hu.eventually_mem (hau (mem_singleton _))] with z hz
  intro t ht r hr
  exact hw (hub (show (z,t,r) ∈ U ×ˢ B from ⟨hz, hkb ⟨ht,hr⟩⟩))

theorem tube_path {P : Phase d → Prop} (h : ∀ᶠ z in 𝓝 (a,(0 : Space d)), P z) :
    ∀ᶠ z in 𝓝 (a,(0 : Space d)), ∀ t ∈ Icc (-2 : ℝ) 2, P (S.Φ (z,t)) := by
  filter_upwards [S.tube h] with z hz
  intro t ht
  simpa only [scale_apply, one_smul] using hz t ht 1 (by constructor <;> norm_num)

/-- Endpoint in position coordinates at time one. -/
def X (z : Phase d) : Space d := (S.Φ (z,1)).1

/-- Endpoint in momentum coordinates at time one. -/
def P (z : Phase d) : Space d := (S.Φ (z,1)).2

theorem smooth_X : ContDiff ℝ ∞ S.X :=
  (S.smooth.comp (contDiff_id.prodMk contDiff_const)).fst

theorem smooth_P : ContDiff ℝ ∞ S.P :=
  (S.smooth.comp (contDiff_id.prodMk contDiff_const)).snd

theorem X_zero {x : Space d} (h : Regular G S.F (x,0)) : S.X (x,0) = x :=
  congrArg Prod.fst (S.stationary x h 1)

/-- Time dilation and initial momentum dilation agree in position. -/
theorem scaling :
    ∀ᶠ z in 𝓝 (a,(0 : Space d)), ∀ r ∈ Icc (-2 : ℝ) 2, S.X (scale r z) = (S.Φ (z,r)).1 := by
  filter_upwards [S.tube S.near, S.tube_path S.near] with z hscale hpath
  intro r hr
  let γ : ℝ → Phase d := fun s => scale r (S.Φ (z,r*s))
  have hc (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt γ (S.F (γ s)) s := by
    have hmem : r*s ∈ Icc (-2:ℝ) 2 := by
      constructor
      · nlinarith [mul_le_mul_of_nonneg_right hr.1 hs.1, hs.2]
      · nlinarith [mul_le_mul_of_nonneg_right hr.2 hs.1, hs.2]
    have h := hpath _ hmem
    have hF : S.F (γ s) = r • scale r (S.F (S.Φ (z,r*s))) := by
      rw [(hscale _ hmem r hr).field_eq, h.field_eq]
      exact field_scale (h.smooth.differentiableAt (by simp)) h.symm r
    have htime : HasDerivAt (fun t => r*t) r s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul r
    have hd := (scale r (d := d)).hasFDerivAt.comp_hasDerivAt s
      ((S.ode z (r*s)).scomp s htime)
    rw [map_smul] at hd
    rw [hF]
    exact hd
  have hγ : S.Φ (scale r z,0) = γ 0 := by simp [γ, S.initial]
  have he : S.Φ (scale r z,1) = γ 1 :=
    Modal.eqOn_of_locallyLipschitz
      (S.smooth_F.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz ordConnected_Icc
      (fun s _ => S.ode (scale r z) s) hc (left_mem_Icc.mpr zero_le_one) hγ
      (right_mem_Icc.mpr zero_le_one)
  simpa only [X, γ, mul_one, scale_apply] using congrArg Prod.fst he

theorem radial_derivatives :
    ∀ᶠ z in 𝓝 (a,(0 : Space d)),
      fderiv ℝ S.X (z.1,0) (0,z.2) = G z.1 z.2 ∧
      fderiv ℝ S.X z (0,z.2) = G (S.X z) (S.P z) := by
  filter_upwards [S.scaling, S.near, S.tube_path S.near] with z hscale hz hnear
  have hder (r : ℝ) (hr : r ∈ Ioo (-2:ℝ) 2) :
      fderiv ℝ S.X (scale r z) (0,z.2) = (S.F (S.Φ (z,r))).1 := by
    have hp : HasDerivAt (fun t => scale t z) (0,z.2) r := by
      simpa only [scale_apply, one_smul] using
        HasDerivAt.prodMk (hasDerivAt_const r z.1) ((hasDerivAt_id' r).smul_const z.2)
    have he : (S.X ∘ fun t => scale t z) =ᶠ[𝓝 r] fun t => (S.Φ (z,t)).1 :=
      (isOpen_Ioo.eventually_mem hr).mono fun t ht => hscale t (Ioo_subset_Icc_self ht)
    have h := (S.smooth_X.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hp
    have hh := (hasFDerivAt_fst (𝕜 := ℝ) (p := S.Φ (z,r))).comp_hasDerivAt r (S.ode z r)
    exact (h.congr_of_eventuallyEq he.symm).unique hh
  constructor
  · simpa only [scale_apply, zero_smul, S.initial, hz.first] using
      hder 0 (by constructor <;> norm_num)
  · have h := hder 1 (by constructor <;> norm_num)
    rw [scale_apply, one_smul, (hnear 1 (by constructor <;> norm_num)).first] at h
    exact h

/-- Derivative on the zero section, in both variables. -/
theorem dX_zero :
    ∀ᶠ x in 𝓝 a, ∀ v : Phase d, fderiv ℝ S.X (x,0) v = v.1 + G x v.2 := by
  have hzero : (fun x => S.X (x,0)) =ᶠ[𝓝 a] id := by
    have hc : Tendsto (fun x => (x,(0 : Space d))) (𝓝 a) (𝓝 (a,0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact (hc.eventually S.near).mono fun _ hz => S.X_zero hz
  obtain ⟨U,B,hu,ha,hb,hb0,hub⟩ := mem_nhds_prod_iff'.mp S.radial_derivatives
  filter_upwards [hu.eventually_mem ha, eventually_eventually_nhds.mpr hzero] with x hx he
  have hX := (S.smooth_X.differentiable (by simp) (x,0)).hasFDerivAt
  have hcomp := hX.comp x (hasFDerivAt_prodMk_left x (0 : Space d))
  have he' : (S.X ∘ fun w => (w,0)) =ᶠ[𝓝 x] id := he
  have h1 (w : Space d) : fderiv ℝ S.X (x,0) (w,0) = w :=
    DFunLike.congr_fun (hcomp.unique
      ((hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq he')) w
  let L := fderiv ℝ S.X (x,0) ∘L ContinuousLinearMap.inr ℝ (Space d) (Space d)
  have hL : L =ᶠ[𝓝 0] G x :=
    (hb.eventually_mem hb0).mono fun w hw => (hub (show (x,w) ∈ U ×ˢ B from ⟨hx,hw⟩)).1
  have h2 (w : Space d) : fderiv ℝ S.X (x,0) (0,w) = G x w :=
    DFunLike.congr_fun (L.hasFDerivAt.unique ((G x).hasFDerivAt.congr_of_eventuallyEq hL)) w
  intro v
  calc
    _ = fderiv ℝ S.X (x,0) ((v.1,0) + (0,v.2)) := by simp
    _ = _ := by rw [map_add, h1, h2]

end Spray

end Kirchhoff.Weights.Domains.Chart.Characteristics
