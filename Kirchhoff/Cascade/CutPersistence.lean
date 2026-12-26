module

public import Kirchhoff.Cascade.CutDecay

@[expose] public section

/-!
# Continuation and uniform exponential tails on physical sections

An implicit function in the supremum norm continues the entire cut
orbit. We compare with the specific two continued marked points using the
same localized maps on each of the infinite tails.
-/

noncomputable section

open Set Filter BoundedContinuousFunction
open scoped Topology ContDiff

namespace Kirchhoff.Cascade.Cut
open Modal Modal.Mark Slow.Continuation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι} {b : Cut r k}
    {p : Base ι} {x : ℤ →ᵇ Coords r} {l u : Coords r}

private theorem future_index :
    Tendsto (fun n : ℕ => (n:ℤ)+1) atTop atTop :=
  tendsto_atTop_mono (fun n : ℕ => show (n : ℤ) ≤ (n : ℤ) + 1 by omega) tendsto_natCast_atTop_atTop

private theorem past_index :
    Tendsto (fun n : ℕ => -((n:ℤ)+1)) atTop atBot :=
  tendsto_neg_atTop_atBot.comp future_index

theorem Nominal.inside (h : b.Nominal p x l u) (j : Fin 3) :
    closure ((fun n => (p,x n)) '' {n | tag n = j}) ⊆ b.source j := by
  fin_cases j
  · have ht : Tendsto (fun n : ℕ => (p,x (-((n:ℤ)+1)))) atTop (𝓝 (p,l)) :=
      tendsto_const_nhds.prodMk_nhds (h.past.comp past_index)
    refine (closure_minimal ?_ ht.isCompact_insert_range.isClosed).trans ?_
    · rintro _ ⟨n,hn,rfl⟩
      have hn' : n < 0 := by
        by_contra! hn'
        have hm : tag n = 0 := hn
        simp only [tag, ite_eq_right (not_lt.mpr hn')] at hm
        split at hm <;> contradiction
      exact Or.inr ⟨(-n-1).toNat, by dsimp; rw [show -((↑(-n-1).toNat:ℤ)+1) = n by omega]⟩
    · rintro _ (rfl | ⟨n,rfl⟩)
      · exact h.first.mem
      · simpa only [tag_left (show -((n:ℤ)+1) < 0 by omega)] using! h.mem (-((n:ℤ)+1))
  · refine (closure_minimal (t := {(p,x 0)}) ?_ isClosed_singleton).trans ?_
    · rintro _ ⟨n,hn,rfl⟩
      have hm : tag n = 1 := hn
      have hn' : n = 0 := by
        unfold tag at hm
        split_ifs at hm <;> first | assumption | contradiction
      simp [hn']
    · simpa only [singleton_subset_iff,tag_zero] using! h.mem 0
  · have ht : Tendsto (fun n : ℕ => (p,x ((n:ℤ)+1))) atTop (𝓝 (p,u)) :=
      tendsto_const_nhds.prodMk_nhds (h.future.comp future_index)
    refine (closure_minimal ?_ ht.isCompact_insert_range.isClosed).trans ?_
    · rintro _ ⟨n,hn,rfl⟩
      have hn' : 0 < n := by
        have hm : tag n = 2 := hn
        unfold tag at hm
        split_ifs at hm <;> first | contradiction | omega
      exact Or.inr ⟨(n-1).toNat, by dsimp; rw [show (↑(n-1).toNat:ℤ)+1 = n by omega]⟩
    · rintro _ (rfl | ⟨n,rfl⟩)
      · exact h.last.mem
      · simpa only [tag_right (show 0 < (n:ℤ)+1 by omega)] using! h.mem ((n:ℤ)+1)

theorem Nominal.local_maps (h : b.Nominal p x l u) :
    ∃ G : Fin 3 → Params r → Coords r, (∀ j, ContDiff ℝ ∞ (G j)) ∧
      (∀ᶠ w : Base ι × (ℤ →ᵇ Coords r) in 𝓝 (p,x), ∀ n,
        b.map (tag n) =ᶠ[𝓝 (w.1,w.2 n)] G (tag n)) ∧
      b.map 0 =ᶠ[𝓝 (p,l)] G 0 ∧ b.map 2 =ᶠ[𝓝 (p,u)] G 2 := by
  choose G hG he using fun j =>
    Slow.exists_contDiff_extension (compact_hits p x tag j) (b.open_source j)
      (h.inside j) (b.smooth_on j)
  have hL : (p,l) ∈ closure ((fun n => (p,x n)) '' {n | tag n = 0}) := by
    have ht : Tendsto (fun n => (p,x n)) atBot (𝓝 (p,l)) :=
      tendsto_const_nhds.prodMk_nhds h.past
    apply mem_closure_of_tendsto ht
    filter_upwards [eventually_lt_atBot (0:ℤ)] with n hn
    exact ⟨n,tag_left hn,rfl⟩
  have hR : (p,u) ∈ closure ((fun n => (p,x n)) '' {n | tag n = 2}) := by
    have ht : Tendsto (fun n => (p,x n)) atTop (𝓝 (p,u)) :=
      tendsto_const_nhds.prodMk_nhds h.future
    apply mem_closure_of_tendsto ht
    filter_upwards [eventually_gt_atTop (0:ℤ)] with n hn
    exact ⟨n,tag_right hn,rfl⟩
  let U := fun j : Fin 3 => interior {v | b.map j v = G j v}
  have hU (j : Fin 3) : closure ((fun n => (p,x n)) '' {n | tag n = j}) ⊆ U j :=
    fun v hv => mem_interior_iff_mem_nhds.mpr (he j v hv)
  refine ⟨G,hG,?_,he 0 _ hL,he 2 _ hR⟩
  filter_upwards [nearby_hits (fun _ => isOpen_interior) hU] with w hw n
  exact mem_interior_iff_mem_nhds.mp (hw (tag n) (subset_closure ⟨n,rfl,rfl⟩))

variable {h : ι → ℝ} {β E : ℝ}

omit [DecidableEq ι] in
theorem params_smooth : ContDiff ℝ ∞ (params (ι := ι) β E) :=
  contDiff_const.prodMk contDiff_id

theorem Nominal.smooth_orbit (hn : b.Nominal (params β E h) x l u) :
    ∃ (f : (ι → ℝ) → (ℤ →ᵇ Coords r)) (K : ℝ),
      0 < K ∧ f h = x ∧ ContDiffAt ℝ ∞ f h ∧
      ∀ᶠ q in 𝓝 h, ContinuousAt f q ∧ b.Orbit (params β E q) (f q) ∧
        (∀ j, closure ((fun n => (params β E q,f q n)) '' {n | tag n = j}) ⊆ b.source j) ∧
        Bilateral.HasInverse (b.matrix (params β E q) (f q)) (fun _ => 1) K := by
  obtain ⟨_,hI⟩ := hn.inverse
  obtain ⟨g,K,hK,hg,h0,he,_⟩ :=
    continue_inverse b.smooth_on b.open_source hn.inside hn.step (fun _ _ => rfl) hI
  let f := g ∘ params β E
  have hf : ContDiffAt ℝ ∞ f h := hg.comp h params_smooth.contDiffAt
  have hf₁ : ContDiffAt ℝ 1 f h := hf.of_le (by simp)
  refine ⟨f,K,hK,h0,hf,?_⟩
  filter_upwards [hf₁.eventually (by simp),params_smooth.continuous.continuousAt.eventually he]
    with q hq ht
  exact ⟨hq.continuousAt,⟨fun n => ht.2.1 (tag n) (subset_closure ⟨n,rfl,rfl⟩),ht.1⟩,
    ht.2.1,ht.2.2⟩

private theorem constant_path {l : (ι → ℝ) → Coords r} (hl : ContinuousAt l h) :
    ContinuousAt (fun q => BoundedContinuousFunction.const ℤ (l q)) h := by
  have hi : Isometry (BoundedContinuousFunction.const ℤ (β := Coords r)) := by
    apply Isometry.of_dist_eq
    intro y z
    rw [dist_eq_norm,dist_eq_norm]
    exact norm_const_eq (α := ℤ) (y-z)
  exact hi.continuous.continuousAt.comp hl

private theorem embed_deriv {G : Params r → Coords r} (hG : ContDiff ℝ ∞ G)
    (z v : Coords r) :
    fderiv ℝ (fun w : (ι → ℝ) × Coords r => G (params β E w.1,w.2)) (h,z) (0,v) =
      fderiv ℝ G (params β E h,z) (0,v) := by
  let M := fun w : (ι → ℝ) × Coords r => G (params β E w.1,w.2)
  have hM : ContDiff ℝ ∞ M :=
    hG.comp ((params_smooth.comp contDiff_fst).prodMk contDiff_snd)
  have h₁ := ((hM.differentiable (by simp)) (h,z)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right h z)
  have h₂ := ((hG.differentiable (by simp)) (params β E h,z)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right (params β E h) z)
  exact congrArg (fun A : Coords r →L[ℝ] Coords r => A v) (h₁.unique h₂)

open Real in

private theorem tail_bound {t k x D C μ r : ℝ} (hμ : 0 < μ) (hr : μ ≤ r) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hx : x ≤ D) (h : k ≤ t → x ≤ C * exp (-r * (t-k))) :
    x ≤ (D+C) * exp (μ*k) * exp (-μ*t) := by
  rw [mul_assoc, ← exp_add]
  rcases le_total k t with hk | hk
  · refine (h hk).trans (mul_le_mul (by linarith) (exp_le_exp.mpr ?_)
      (exp_pos _).le (by linarith))
    nlinarith
  · refine hx.trans ((le_add_of_nonneg_right hC).trans ?_)
    exact le_mul_of_one_le_right (add_nonneg hD hC) (Real.one_le_exp (by nlinarith))

variable {l u : (ι → ℝ) → Coords r} {f : (ι → ℝ) → (ℤ →ᵇ Coords r)}

open Real in
private theorem extend_tails {i j : ℤ} {a d C A : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hf : ContinuousAt f h) (hl : ContinuousAt l h) (hu : ContinuousAt u h)
    (hi : ∀ᶠ q in 𝓝 h, ∀ n : ℤ, n ≤ i →
      ‖f q n - l q‖ ≤ C * exp (-a * ((i:ℝ)-n)))
    (hj : ∀ᶠ q in 𝓝 h, ∀ n : ℤ, j ≤ n →
      ‖f q n - u q‖ ≤ A * exp (-d * ((n:ℝ)-j))) :
    ∃ μ M : ℝ, 0 < μ ∧ 0 ≤ M ∧ ∀ᶠ q in 𝓝 h, Geometric μ M (f q) (l q) (u q) := by
  let μ := min a d
  have hμ : 0 < μ := lt_min ha hd
  let D := ‖f h‖ + ‖l h‖ + ‖u h‖ + 1
  have hD : 0 ≤ D := by unfold D; positivity
  let L := (D+C) * exp (μ * -(i:ℝ))
  let R := (D+A) * exp (μ * ((j:ℝ)-1))
  have hL : 0 ≤ L := by unfold L; positivity
  have hb : ∀ᶠ q in 𝓝 h, ‖f q‖ + ‖l q‖ + ‖u q‖ < D :=
    ((hf.norm.add hl.norm).add hu.norm).eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨μ,max L R,hμ,hL.trans (le_max_left _ _),?_⟩
  filter_upwards [hb,hi,hj] with q hq hqL hqR
  constructor
  · intro n
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
    apply tail_bound hμ (min_le_left _ _) hC hD
    · refine (norm_sub_le _ _).trans ?_
      linarith [(f q).norm_coe_le_norm (-(n:ℤ)),norm_nonneg (u q)]
    · intro hn
      have ht : -(n:ℝ) ≤ i := by linarith
      have h₀ := hqL (-(n:ℤ)) (by exact_mod_cast ht)
      push_cast at h₀
      rwa [show (n:ℝ) - -i = (i:ℝ) - -n by ring]
  · intro n
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
    apply tail_bound hμ (min_le_right _ _) hA hD
    · refine (norm_sub_le _ _).trans ?_
      linarith [(f q).norm_coe_le_norm ((n:ℤ)+1),norm_nonneg (l q)]
    · intro hn
      have ht : (j:ℝ) ≤ n+1 := by linarith
      have h₀ := hqR ((n:ℤ)+1) (by exact_mod_cast ht)
      push_cast at h₀
      rwa [show (n:ℝ) - (j-1) = n+1 - (j:ℝ) by ring]

/-- The specific fixed points and the physical orbit move together, with
uniform inverse and tail estimates on one frequency neighborhood. -/
theorem Nominal.persist (hn : b.Nominal (params β E h) x (l h) (u h))
    (hl : ContinuousAt l h) (hu : ContinuousAt u h)
    (hlf : ∀ᶠ q in 𝓝 h, b.Fixed 0 (params β E q) (l q))
    (huf : ∀ᶠ q in 𝓝 h, b.Fixed 2 (params β E q) (u q)) :
    ∃ (f : (ι → ℝ) → (ℤ →ᵇ Coords r)) (μ C K : ℝ),
      0 < μ ∧ 0 ≤ C ∧ 0 < K ∧ f h = x ∧ ContDiffAt ℝ ∞ f h ∧
      ∀ᶠ q in 𝓝 h, ContinuousAt f q ∧ b.Continued μ C K (params β E q) (f q) (l q) (u q) := by
  obtain ⟨f,K,hK,h0,hf,hO⟩ := hn.smooth_orbit
  obtain ⟨G,hG,he,heL,heU⟩ := hn.local_maps
  obtain ⟨K₀,hI⟩ := hn.inverse
  let M := fun j (w : (ι → ℝ) × Coords r) => G j (params β E w.1,w.2)
  have hM (j : Fin 3) : ContDiff ℝ ∞ (M j) :=
    (hG j).comp ((params_smooth.comp contDiff_fst).prodMk contDiff_snd)
  have hp : ContinuousAt (params β E) h := params_smooth.continuous.continuousAt
  have ht : Tendsto (fun q => (params β E q,f q)) (𝓝 h) (𝓝 (params β E h,x)) := by
    rw [← h0]
    exact hp.prodMk_nhds hf.continuousAt
  have hfR : ∀ᶠ q in 𝓝 h, ∀ n, f q (n+1) = M (tag n) (q,f q n) := by
    filter_upwards [hO,ht.eventually he] with q hq hq' n
    exact (hq.2.1.step n).trans (hq' n).self_of_nhds
  have hA (n : ℤ) (v : Coords r) :
      fderiv ℝ (M (tag n)) (h,f h n) (0,v) = b.matrix (params β E h) x n v := by
    rw [h0,matrices_apply,(he.self_of_nhds n).fderiv_eq]
    exact embed_deriv (hG _) _ v
  have hlR : ∀ᶠ q in 𝓝 h, ∀ _ : ℤ, l q = M 0 (q,l q) := by
    filter_upwards [hlf,(hp.prodMk_nhds hl).eventually heL] with q hq hq' _
    exact hq.eq.trans hq'
  have huR : ∀ᶠ q in 𝓝 h, ∀ _ : ℤ, u q = M 2 (q,u q) := by
    filter_upwards [huf,(hp.prodMk_nhds hu).eventually heU] with q hq hq' _
    exact hq.eq.trans hq'
  have hL := Slow.Persistence.left_decay (d := fun _ => 0) hM hf.continuousAt
    (constant_path hl) hfR hlR hA hI
    ((eventually_lt_atBot (0:ℤ)).mono (fun _ hi => tag_left hi))
    (by simpa only [h0,sub_self,BoundedContinuousFunction.const_apply'] using
      hn.past.sub (tendsto_const_nhds (x := l h)))
  have hR := Slow.Persistence.right_decay (d := fun _ => 2) hM hf.continuousAt
    (constant_path hu) hfR huR hA hI
    ((eventually_gt_atTop (0:ℤ)).mono (fun _ hi => tag_right hi))
    (by simpa only [h0,sub_self,BoundedContinuousFunction.const_apply'] using
      hn.future.sub (tendsto_const_nhds (x := u h)))
  obtain ⟨i,a,ha,C,hC,hi⟩ := hL
  obtain ⟨j,d,hd,A,hB,hj⟩ := hR
  obtain ⟨μ,D,hμ,hD,hg⟩ := extend_tails ha hd hC hB hf.continuousAt hl hu hi hj
  refine ⟨f,μ,D,K,hμ,hD,hK,h0,hf,?_⟩
  filter_upwards [hO,hg,hlf,huf] with q hq hgeom hfirst hlast
  exact ⟨hq.1,hq.2.1,hfirst,hlast,hgeom,hq.2.2.2,hq.2.2.1⟩

end Kirchhoff.Cascade.Cut
