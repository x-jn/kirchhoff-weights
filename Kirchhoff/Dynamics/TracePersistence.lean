module

public import Kirchhoff.Dynamics.TraceManifold
public import Kirchhoff.Slow.InversePersistence

@[expose] public section

/-!
# Persistence of the transverse branches and their dimensions

A small change in the inverse of the difference operator moves the two
projections by less than one, simultaneously at every mark. The old
forward space is then disjoint from the new backward space and conversely.
This gives the exact tangent dimensions for the nearby nonlinear orbits.
-/

noncomputable section

open Filter Set Module BoundedContinuousFunction
open scoped ContDiff Topology
open Kirchhoff.Bilateral

namespace Kirchhoff.Dichotomy

universe u v

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A B : ℤ → V →L[ℝ] V} {K L : ℝ} {G H : (ℤ →ᵇ V) →L[ℝ] (ℤ →ᵇ V)}

/-- Quantitative separation of traces of two nearby recurrences. -/
theorem disjoint_of_close (ha : HasInverse A (fun _ => 1) K)
    (hb : HasInverse B (fun _ => 1) L)
    (hg : ∀ y n, G y (n+1) = A n (G y n) + y (n+1))
    (hh : ∀ y n, H y (n+1) = B n (H y n) + y (n+1))
    (h : ‖G - H‖ < 1) (k : ℤ) : Disjoint (forward A k) (backward B k) := by
  rw [Submodule.disjoint_def]
  intro v hs hu
  have a := projections hg k v
  have b := projections hh k v
  have h₁ : G (spike k v) k = v := sub_eq_zero.mp
    (Submodule.disjoint_def.mp (isCompl_of_inverse ha k).disjoint _
      ((forward A k).sub_mem a.1 hs) a.2)
  have h₂ : H (spike k v) k = 0 :=
    Submodule.disjoint_def.mp (isCompl_of_inverse hb k).disjoint _ b.1
      (by simpa only [sub_add_cancel] using (backward B k).add_mem b.2 hu)
  have h₃ := ((((G-H) (spike k v)).norm_coe_le_norm k).trans
    ((G-H).le_opNorm_of_le (spike_norm_le k v)))
  change ‖G (spike k v) k - H (spike k v) k‖ ≤ ‖G-H‖ * ‖v‖ at h₃
  rw [h₁,h₂,sub_zero] at h₃
  by_contra hv
  exact (not_lt_of_ge h₃) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hv) h)

variable [FiniteDimensional ℝ V]

theorem ranks_of_close (ha : HasInverse A (fun _ => 1) K)
    (hb : HasInverse B (fun _ => 1) L)
    (hg : ∀ y n, G y (n+1) = A n (G y n) + y (n+1))
    (hh : ∀ y n, H y (n+1) = B n (H y n) + y (n+1))
    (h : ‖G - H‖ < 1) (k : ℤ) :
    finrank ℝ (forward B k) = finrank ℝ (forward A k) ∧
    finrank ℝ (backward B k) = finrank ℝ (backward A k) := by
  have h' : ‖H - G‖ < 1 := by rw [norm_sub_rev]; exact h
  have a := Submodule.finrank_add_eq_of_isCompl (isCompl_of_inverse ha k)
  have b := Submodule.finrank_add_eq_of_isCompl (isCompl_of_inverse hb k)
  have d := Submodule.finrank_add_finrank_le_of_disjoint (disjoint_of_close ha hb hg hh h k)
  have e := Submodule.finrank_add_finrank_le_of_disjoint (disjoint_of_close hb ha hh hg h' k)
  omega

open Slow.Continuation Slow.Persistence

variable {I : Type v} [Fintype I] {P : Type u}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {M : I → P × V → V} {p : P} {c : ℤ → I} {D : I → Set (P × V)} {x : ℤ →ᵇ V}

omit [FiniteDimensional ℝ V] in
private theorem inverse_rows (hg : ∀ u n, G u (n+1) = u (n+1) - A n (u n))
    (hi : G.IsInvertible) (y : ℤ →ᵇ V) (n : ℤ) :
    G.inverse y (n+1) = A n (G.inverse y n) + y (n+1) := by
  obtain ⟨e,rfl⟩ := hi
  have h := hg (e.symm y) n
  change e (e.symm y) (n+1) = _ at h
  rw [e.apply_symm_apply] at h
  rw [ContinuousLinearMap.inverse_equiv]
  exact sub_eq_iff_eq_add'.mp h.symm

/-- One neighbourhood works for both ranks and infinitely many marks. -/
theorem ranks_local (hM : ∀ i, ContDiffOn ℝ ∞ (M i) (D i))
    (hD : ∀ i, IsOpen (D i))
    (hsub : ∀ i, closure ((fun n => (p,x n)) '' {n | c n = i}) ⊆ D i)
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,x n) (0,v) = A n v)
    (hi : HasInverse A (fun _ => 1) K) :
    ∀ᶠ w : P × (ℤ →ᵇ V) in 𝓝 (p,x), ∀ k : ℤ,
      finrank ℝ (forward (matrices M c w.1 w.2) k) = finrank ℝ (forward A k) ∧
      finrank ℝ (backward (matrices M c w.1 w.2) k) = finrank ℝ (backward A k) := by
  obtain ⟨N,hN,he⟩ := localize hM hD hsub
  let R := fun w : P × (ℤ →ᵇ V) =>
    fderiv ℝ (S N hN c) w ∘L .inr ℝ P (ℤ →ᵇ V)
  have hc : ContinuousAt R (p,x) :=
    ((contDiff_S N hN c).contDiffAt.continuousAt_fderiv (by simp)).clm_comp continuousAt_const
  have hR (u : ℤ →ᵇ V) (n : ℤ) : R (p,x) u (n+1) = u (n+1) - A n (u n) := by
    change fderiv ℝ (S N hN c) (p,x) (0,u) (n+1) = _
    rw [fderiv_S, add_sub_cancel_right, ← (he.self_of_nhds n).2.fderiv_eq, ← hA]
  have hr : (R (p,x)).IsInvertible := difference_isInvertible hR hi
  obtain ⟨_,_,hb⟩ := uniform_inverse_near hr
  have ht : ContinuousAt (fun w => (R w).inverse) (p,x) :=
    (hr.contDiffAt_map_inverse (n := 1)).continuousAt.comp hc
  have hclose : ∀ᶠ w in 𝓝 (p,x), ‖(R (p,x)).inverse - (R w).inverse‖ < 1 := by
    filter_upwards [ht.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with w hw
    rwa [← dist_eq_norm, dist_comm]
  filter_upwards [hc.eventually hb, he, hclose] with w hw hne hbw
  have hr' (u : ℤ →ᵇ V) (n : ℤ) :
      R w u (n+1) = u (n+1) - matrices M c w.1 w.2 n (u n) := by
    change fderiv ℝ (S N hN c) w (0,u) (n+1) = _
    rw [fderiv_S, add_sub_cancel_right, matrices_apply, (hne n).2.fderiv_eq]
  exact ranks_of_close hi (hasInverse_of_difference hr' hw.1 hw.2)
    (inverse_rows hR hr) (inverse_rows hr' hw.1) hbw

open Metric in
private theorem jump_global (hM : ∀ i, ContDiff ℝ ∞ (M i))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,x n) (0,v) = A n v)
    (hi : HasInverse A (fun _ => 1) K) :
    ∃ r > (0 : ℝ), ∀ᶠ w : P × (ℤ →ᵇ V) in 𝓝 (p,x),
      ∀ᶠ z in 𝓝 w.2, ∀ k : ℤ,
        (∀ n, n+1 ≠ k → z (n+1) - w.2 (n+1) = M (c n) (w.1,z n) - M (c n) (w.1,w.2 n)) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖z n - w.2 n‖ ≤ C * Real.exp (-r * |(n : ℝ) - k|) := by
  let R := fderiv ℝ (S M hM c) (p,x) ∘L .inr ℝ P (ℤ →ᵇ V)
  have hR (u : ℤ →ᵇ V) (n : ℤ) : R u (n+1) = u (n+1) - A n (u n) := by
    change fderiv ℝ (S M hM c) (p,x) (0,u) (n+1) = _
    rw [fderiv_S, add_sub_cancel_right, ← hA]
  have hr : R.IsInvertible := difference_isInvertible hR hi
  have hG := inverse_rows hR hr
  obtain ⟨G,hG'⟩ := hr
  rw [← hG',ContinuousLinearMap.inverse_equiv] at hG
  obtain ⟨δ,hδ,r,hr,hdec⟩ := decay_single (G := G.symm) hG
  have hs : ∀ᶠ w : P × (ℤ →ᵇ V) in 𝓝 (p,x), ∀ i : I,
      ∀ᶠ z in 𝓝 w.2, ∀ n : ℤ,
        ‖M i (w.1,z n) - M i (w.1,w.2 n) - fderiv ℝ (M i) (p,x n) (0,z n - w.2 n)‖ ≤
          δ * ‖z n - w.2 n‖ := by
    apply eventually_all.mpr
    intro i
    obtain ⟨η,hη,hder⟩ := Slow.Stable.uniform_radius
      ((hM i).continuous_fderiv (by simp)) (max ‖p‖ ‖x‖) hδ
    have hit (w : P × (ℤ →ᵇ V)) (hw : w ∈ ball (p,x) η) (n : ℤ) :
        (w.1,w.2 n) ∈ ball (p,x n) η := by
      rw [mem_ball, Prod.dist_eq]
      apply lt_of_le_of_lt (max_le_max le_rfl (dist_coe_le_dist n))
      simpa only [mem_ball, Prod.dist_eq] using hw
    filter_upwards [ball_mem_nhds (p,x) hη] with w hw
    have ht : Tendsto (fun z => (w.1,z)) (𝓝 w.2) (𝓝 w) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually (isOpen_ball.mem_nhds hw)] with z hz
    intro n
    have hp : ‖(p,x n)‖ ≤ max ‖p‖ ‖x‖ := max_le_max le_rfl (x.norm_coe_le_norm n)
    have h := (convex_ball (p,x n) η).norm_image_sub_le_of_norm_fderiv_le'
      (fun a _ => (hM i).differentiable (by simp) a) (hder _ hp)
      (hit w hw n) (hit (w.1,z) hz n)
    have he : (w.1,z n) - (w.1,w.2 n) = (0,z n - w.2 n) := by ext <;> simp
    change ‖M i (w.1,z n) - M i (w.1,w.2 n) -
      fderiv ℝ (M i) (p,x n) ((w.1,z n) - (w.1,w.2 n))‖ ≤
        δ * ‖(w.1,z n) - (w.1,w.2 n)‖ at h
    rw [he] at h
    simpa [Prod.norm_def] using h
  refine ⟨r,hr,?_⟩
  filter_upwards [hs] with w hw
  filter_upwards [eventually_all.mpr hw] with z hz
  intro k he
  apply hdec k (z-w.2)
  intro n hn
  rw [sub_apply, sub_apply, he n hn, ← hA]
  exact hz (c n) n

/-- A common rate for nearby orbits and all jump locations. The nominal
linearization suffices for the difference of the two nearby paths. -/
theorem jump_nearby (hM : ∀ i, ContDiffOn ℝ ∞ (M i) (D i))
    (hD : ∀ i, IsOpen (D i))
    (hsub : ∀ i, closure ((fun n => (p,x n)) '' {n | c n = i}) ⊆ D i)
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,x n) (0,v) = A n v)
    (hi : HasInverse A (fun _ => 1) K) :
    ∃ r > (0 : ℝ), ∀ᶠ w : P × (ℤ →ᵇ V) in 𝓝 (p,x),
      (∀ n, w.2 (n+1) = M (c n) (w.1,w.2 n)) → ∀ k : ℤ,
      ∀ᶠ z in 𝓝 w.2, (∀ n, n+1 ≠ k → z (n+1) = M (c n) (w.1,z n)) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖z n - w.2 n‖ ≤ C * Real.exp (-r * |(n : ℝ) - k|) := by
  obtain ⟨N,hN,he⟩ := localize hM hD hsub
  have hA' (n : ℤ) (v : V) : fderiv ℝ (N (c n)) (p,x n) (0,v) = A n v := by
    rw [← (he.self_of_nhds n).2.fderiv_eq,hA]
  obtain ⟨r,hr,hjump⟩ := jump_global hN hA' hi
  refine ⟨r,hr,?_⟩
  filter_upwards [hjump, he, eventually_eventually_nhds.mpr he] with w hw hw' hw''
  intro hx k
  have ht : Tendsto (fun z => (w.1,z)) (𝓝 w.2) (𝓝 w) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hw,ht.eventually hw''] with z hz hz'
  intro heq
  apply hz k
  intro n hn
  rw [heq n hn, hx n, (hw' n).2.self_of_nhds]
  exact congrArg (fun v => v - N (c n) (w.1,w.2 n)) (hz' n).2.self_of_nhds

/-- The continued orbit depends smoothly on parameters in one open
neighbourhood. At all marks the two nonlinear trace manifolds persist,
with the same respective dimensions as those of the original orbit. -/
theorem transverse_continuation (hM : ∀ i, ContDiffOn ℝ ∞ (M i) (D i))
    (hD : ∀ i, IsOpen (D i))
    (hsub : ∀ i, closure ((fun n => (p,x n)) '' {n | c n = i}) ⊆ D i)
    (hx : ∀ n, x (n+1) = M (c n) (p,x n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,x n) (0,v) = A n v)
    (hi : HasInverse A (fun _ => 1) K) :
    ∃ f : P → (ℤ →ᵇ V), ∃ C > (0 : ℝ), ∃ r > (0 : ℝ), f p = x ∧
      (∀ᶠ w : P × (ℤ →ᵇ V) in 𝓝 (p,x),
        (∀ n, w.2 (n+1) = M (c n) (w.1,w.2 n)) ↔ f w.1 = w.2) ∧
      ∀ᶠ q in 𝓝 p, let B := matrices M c q (f q)
        ContDiffAt ℝ ∞ f q ∧ (∀ n, f q (n+1) = M (c n) (q,f q n)) ∧
        (∀ i, closure ((fun n => (q,f q n)) '' {n | c n = i}) ⊆ D i) ∧
        HasInverse B (fun _ => 1) C ∧
        ∀ k,
          TransverseTraces (fun n y => M (c n) (q,y)) (fun n => {y | (q,y) ∈ D (c n)})
            (f q) k (forward B k) (backward B k) r ∧
          finrank ℝ (forward B k) = finrank ℝ (forward A k) ∧
          finrank ℝ (backward B k) = finrank ℝ (backward A k) := by
  obtain ⟨f,C,hC,hf,h0,he,hu⟩ := continue_inverse hM hD hsub hx hA hi
  have ht : Tendsto (fun q => (q,f q)) (𝓝 p) (𝓝 (p,x)) := by
    rw [← h0]
    exact tendsto_id.prodMk_nhds hf.continuousAt
  obtain ⟨r,hr,hjump⟩ := jump_nearby hM hD hsub hA hi
  refine ⟨f,C,hC,r,hr,h0,hu,?_⟩
  filter_upwards [he, ht.eventually (ranks_local hM hD hsub hA hi),
    ht.eventually (eventually_eventually_nhds.mpr hu), ht.eventually hjump] with q hq hdim hnear hj
  obtain ⟨hstep,hdom,hb⟩ := hq
  have hd (n : ℤ) (v : V) :
      fderiv ℝ (M (c n)) (q,f q n) (0,v) = matrices M c q (f q) n v := rfl
  have hs : ContDiffAt ℝ ∞ f q := by
    obtain ⟨g,hg,hqg,hgstep,_⟩ := continue_local hM hD hdom hstep hd hb
    have hgt : Tendsto (fun a => (a,g a)) (𝓝 q) (𝓝 (q,f q)) := by
      rw [← hqg]
      exact tendsto_id.prodMk_nhds hg.continuousAt
    apply hg.congr_of_eventuallyEq
    filter_upwards [hgstep, hgt.eventually hnear] with a ha huniq
    exact huniq.mp ha
  have htq := transverse_local_of_decay hM hD hdom hstep hd hb hr (hj hstep)
  exact ⟨hs,hstep,hdom,hb,fun k => ⟨htq k,hdim k⟩⟩

/-- The nonlinear, local continuation property in a fixed pair of dimensions.
The inverse bound and the exponential rate can be chosen before the parameter. -/
def PersistentTraces (M : I → P × V → V) (D : I → Set (P × V)) (p : P) (c : ℤ → I)
    (x : ℤ →ᵇ V) (ds du : ℕ) : Prop :=
    ∃ f : P → (ℤ →ᵇ V), ∃ C > (0 : ℝ), ∃ r > (0 : ℝ), f p = x ∧
      (∀ᶠ w : P × (ℤ →ᵇ V) in 𝓝 (p,x),
        (∀ n, w.2 (n+1) = M (c n) (w.1,w.2 n)) ↔ f w.1 = w.2) ∧
      ∀ᶠ q in 𝓝 p, let B := matrices M c q (f q)
        ContDiffAt ℝ ∞ f q ∧ (∀ n, f q (n+1) = M (c n) (q,f q n)) ∧
        (∀ i, closure ((fun n => (q,f q n)) '' {n | c n = i}) ⊆ D i) ∧
        HasInverse B (fun _ => 1) C ∧
        ∀ k,
          TransverseTraces (fun n y => M (c n) (q,y)) (fun n => {y | (q,y) ∈ D (c n)})
            (f q) k (forward B k) (backward B k) r ∧
          finrank ℝ (forward B k) = ds ∧
          finrank ℝ (backward B k) = du

theorem persistent_of_dimensions {ds du : ℕ} (hM : ∀ i, ContDiffOn ℝ ∞ (M i) (D i))
    (hD : ∀ i, IsOpen (D i))
    (hsub : ∀ i, closure ((fun n => (p,x n)) '' {n | c n = i}) ⊆ D i)
    (hx : ∀ n, x (n+1) = M (c n) (p,x n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,x n) (0,v) = A n v)
    (hi : HasInverse A (fun _ => 1) K)
    (hdim : ∀ k, finrank ℝ (forward A k) = ds ∧ finrank ℝ (backward A k) = du) :
    PersistentTraces M D p c x ds du := by
  obtain ⟨f,C,hC,r,hr,h0,hu,h⟩ := transverse_continuation hM hD hsub hx hA hi
  refine ⟨f,C,hC,r,hr,h0,hu,?_⟩
  filter_upwards [h] with q hq
  obtain ⟨hs,hstep,hdom,hb,ht⟩ := hq
  exact ⟨hs,hstep,hdom,hb,fun k =>
    ⟨(ht k).1,(ht k).2.1.trans (hdim k).1,(ht k).2.2.trans (hdim k).2⟩⟩

end Kirchhoff.Dichotomy
