module

public import Kirchhoff.Dynamics.MarkReturn
public import Kirchhoff.Dynamics.Columns

@[expose] public section

/-!
# Marked sections on a common support

Unmarked pairs use the same phase coordinates before and after a
change of support. Extension by zero preserves the section chart.
When all supported frequencies are multiplied by one factor, the
duration is divided by that factor. On the shared coordinates the
return map and its differential are unchanged.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Kirchhoff.Modal.Mark

variable {ι κ : Type*} {r k : ι} {p : Params r}

variable (j : ι ↪ κ)

/-- Restrict a support embedding to the unmarked labels. -/
def unmarkedEmbedding (r : ι) : {i // i ≠ r} ↪ {l // l ≠ j r} where
  toFun i := ⟨j i, j.injective.ne i.property⟩
  inj' _ _ h := Subtype.ext (j.injective (congrArg Subtype.val h))

def extendPairs (r : ι) (q : Coords r) : Coords (j r) :=
  Function.extend (unmarkedEmbedding j r) q 0

private theorem extendPairs_eval (r : ι) (q : Coords r) (i : {i // i ≠ r}) :
    extendPairs j r q (unmarkedEmbedding j r i) = q i :=
  (unmarkedEmbedding j r).injective.extend_apply q 0 i

private theorem extendPairs_zero (r : ι) (q : Coords r) {l : {l // l ≠ j r}}
    (hl : l ∉ range (unmarkedEmbedding j r)) : extendPairs j r q l = 0 :=
  Function.extend_apply' (f := unmarkedEmbedding j r) q 0 l hl

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Insert zero pairs outside the common support. -/
def includeCoords (r : ι) : Coords r →L[ℝ] Coords (j r) :=
  LinearMap.toContinuousLinearMap {
    toFun := extendPairs j r
    map_add' := by
      intro q w
      funext l
      by_cases hl : l ∈ range (unmarkedEmbedding j r)
      · obtain ⟨i,rfl⟩ := hl
        simp only [Pi.add_apply, extendPairs_eval]
      · simp only [Pi.add_apply, extendPairs_zero j r _ hl, zero_add]
    map_smul' := by
      intro a q
      funext l
      by_cases hl : l ∈ range (unmarkedEmbedding j r)
      · obtain ⟨i,rfl⟩ := hl
        simp only [Pi.smul_apply, extendPairs_eval, RingHom.id_apply]
      · simp only [Pi.smul_apply, extendPairs_zero j r _ hl, smul_zero] }

omit [Fintype κ] in
@[simp] theorem includeCoords_eval (r : ι) (q : Coords r) (i : {i // i ≠ r}) :
    includeCoords j r q (unmarkedEmbedding j r i) = q i :=
  extendPairs_eval j r q i

omit [Fintype κ] in
theorem includeCoords_zero (r : ι) (q : Coords r) {l : {l // l ≠ j r}}
    (hl : l.val ∉ range j) : includeCoords j r q l = 0 := by
  apply extendPairs_zero
  rintro ⟨i, rfl⟩
  exact hl ⟨i, rfl⟩

/-- Read the shared components of an ambient section. -/
def restrictCoords (r : ι) : Coords (j r) →L[ℝ] Coords r :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w i => w (unmarkedEmbedding j r i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

@[simp] theorem restrictCoords_includeCoords (r : ι) (q : Coords r) :
    restrictCoords j r (includeCoords j r q) = q :=
  funext (includeCoords_eval j r q)

theorem includeCoords_restrictCoords (r : ι) (w : Coords (j r))
    (hw : ∀ l : {l // l ≠ j r}, l.val ∉ range j → w l = 0) :
    includeCoords j r (restrictCoords j r w) = w := by
  funext l
  by_cases hl : l.val ∈ range j
  · obtain ⟨i, hi⟩ := hl
    have hn : i ≠ r := fun h => l.property (hi.symm.trans (congrArg j h))
    have he : l = unmarkedEmbedding j r ⟨i, hn⟩ := Subtype.ext hi.symm
    rw [he, includeCoords_eval]
    rfl
  · rw [includeCoords_zero j r _ hl, hw l hl]

theorem norm_restrictCoords_le (r : ι) (w : Coords (j r)) :
    ‖restrictCoords j r w‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun i => norm_le_pi_norm w (unmarkedEmbedding j r i))

@[simp] theorem norm_includeCoords (r : ι) (q : Coords r) :
    ‖includeCoords j r q‖ = ‖q‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_) ?_
  · intro l
    by_cases hl : l ∈ range (unmarkedEmbedding j r)
    · obtain ⟨i, rfl⟩ := hl
      rw [includeCoords_eval]
      exact norm_le_pi_norm q i
    · change ‖extendPairs j r q l‖ ≤ _
      rw [extendPairs_zero j r _ hl, norm_zero]
      exact norm_nonneg _
  · simpa only [restrictCoords_includeCoords] using
      norm_restrictCoords_le j r (includeCoords j r q)

omit [Fintype κ] in
@[simp] theorem read_liftState (r : ι) (z : State ι) :
    read (j r) (liftState j z) = includeCoords j r (read r z) := by
  funext l
  by_cases hl : l.val ∈ range j
  · obtain ⟨i, hi⟩ := hl
    have hn : i ≠ r := fun h => l.property (hi.symm.trans (congrArg j h))
    have he : l = unmarkedEmbedding j r ⟨i, hn⟩ := Subtype.ext hi.symm
    rw [he, includeCoords_eval]
    change ((liftState j z).1 (j i), (liftState j z).2 (j i)) = (z.1 i, z.2 i)
    rw [liftState_fst, liftState_snd]
  · rw [includeCoords_zero j r _ hl]
    exact Prod.ext (liftState_fst_zero j z hl) (liftState_snd_zero j z hl)

@[simp] theorem includeCoords_refl (r : ι) :
    includeCoords (.refl ι) r = ContinuousLinearMap.id ℝ (Coords r) := by
  apply ContinuousLinearMap.ext
  intro q
  funext i
  exact includeCoords_eval (.refl ι) r q i

/-- Embed the independent coordinates with a supplied ambient frequency
vector. Both the constant coefficient and physical energy are preserved. -/
def extendParams (H : κ → ℝ) (p : Params r) : Params (j r) :=
  ((p.1.1,H), includeCoords j r p.2)

omit [DecidableEq κ] in
theorem extendParams_section (hp : p ∈ admissible r) :
    liftState j (start p) ∈ sectionSet p.1.1.1 p.1.1.2 (j r) := by
  have hs : start p ∈ sectionSet p.1.1.1 p.1.1.2 r :=
    lift_mem_section (show p.2 ∈ domain p.1.1.1 p.1.1.2 r from hp)
  simp only [sectionSet, mem_ofPred_eq, liftState_fst, liftState_snd, energy_liftState]
  exact hs

theorem start_extendParams (H : κ → ℝ) (hp : p ∈ admissible r) :
    start (extendParams j H p) = liftState j (start p) := by
  have h := lift_read (extendParams_section j hp)
  rw [read_liftState, show read r (start p) = p.2 from read_lift _ _ _ _] at h
  exact h

theorem extendParams_admissible (H : κ → ℝ) (hp : p ∈ admissible r) :
    extendParams j H p ∈ admissible (j r) := by
  have h := read_mem_domain (extendParams_section j hp)
  rw [read_liftState, show read r (start p) = p.2 from read_lift _ _ _ _] at h
  exact h

variable {H : κ → ℝ} {a : ℝ}

theorem arc_extendParams (hp : p ∈ admissible r) (hh : ∀ i, H (j i) = a * p.1.2 i)
    (t : ℝ) : arc (extendParams j H p) t = liftState j (arc p (a * t)) := by
  unfold arc
  rw [start_extendParams j H hp]
  change flow p.1.1.1 H (liftState j (start p)) t = _
  rw [flow_lift j (h := a • p.1.2) hh, flow_dilate]

namespace Branch

variable (b : Branch r k) (c : Branch (j r) (j k))

/-- The matching branch can always be chosen in a prescribed
neighbourhood of the scaled physical duration. -/
theorem exists_extension (hp : p ∈ b.source)
    (hh : ∀ i, H (j i) = a * p.1.2 i) (ha : 0 < a)
    {W : Set ℝ} (hW : W ∈ 𝓝 (b.time p / a)) :
    ∃ c : Branch (j r) (j k), extendParams j H p ∈ c.source ∧
      c.time (extendParams j H p) = b.time p / a ∧ c.window ⊆ W := by
  have hd := arc_extendParams j (b.valid hp) hh (b.time p / a)
  rw [mul_div_cancel₀ _ ha.ne'] at hd
  refine exists_branch (extendParams_admissible j H (b.valid hp)) ?_ ?_ ?_ hW
  · change 0 < H (j k)
    rw [hh]
    exact mul_pos ha (b.freq p hp)
  · rw [hd, liftState_fst]
    exact b.height_zero hp
  · rw [hd, liftState_snd]
    exact b.velocity_pos hp

theorem time_extendParams (hp : p ∈ b.source)
    (hh : ∀ i, H (j i) = a * p.1.2 i) (ha : a ≠ 0)
    (hc : extendParams j H p ∈ c.source) (ht : b.time p / a ∈ c.window) :
    c.time (extendParams j H p) = b.time p / a := by
  apply (c.unique _ hc _ ht).mp
  unfold height
  rw [arc_extendParams j (b.valid hp) hh, mul_div_cancel₀ _ ha, liftState_fst]
  exact b.height_zero hp

theorem hit_extendParams (hp : p ∈ b.source)
    (hh : ∀ i, H (j i) = a * p.1.2 i) (ha : a ≠ 0)
    (hc : extendParams j H p ∈ c.source) (ht : b.time p / a ∈ c.window) :
    c.hit (extendParams j H p) = liftState j (b.hit p) := by
  unfold hit
  rw [b.time_extendParams j c hp hh ha hc ht, arc_extendParams j (b.valid hp) hh,
    mul_div_cancel₀ _ ha]

theorem map_extendParams (hp : p ∈ b.source)
    (hh : ∀ i, H (j i) = a * p.1.2 i) (ha : a ≠ 0)
    (hc : extendParams j H p ∈ c.source) (ht : b.time p / a ∈ c.window) :
    c.map (extendParams j H p) = includeCoords j k (b.map p) := by
  unfold map
  rw [b.hit_extendParams j c hp hh ha hc ht, read_liftState]

theorem advance_extendParams (hp : p ∈ b.source)
    (hh : ∀ i, H (j i) = a * p.1.2 i) (ha : a ≠ 0)
    (hc : extendParams j H p ∈ c.source) (ht : b.time p / a ∈ c.window) :
    c.advance (extendParams j H p) = extendParams j H (b.advance p) :=
  Prod.ext rfl (b.map_extendParams j c hp hh ha hc ht)

/-- The spectator label can have any frequency. Its normalized
frequency changes in the same proportion as the active frequencies. -/
theorem passiveTransfer_extendParams (hp : p ∈ b.source)
    (hh : ∀ i, H (j i) = a * p.1.2 i) (ha : a ≠ 0)
    (hc : extendParams j H p ∈ c.source) (ht : b.time p / a ∈ c.window) (ρ : ℝ) :
    passiveTransfer p.1.1.1 H (start (extendParams j H p)) (a * ρ)
      (c.time (extendParams j H p)) =
    passiveTransfer p.1.1.1 p.1.2 (start p) ρ (b.time p) := by
  rw [b.time_extendParams j c hp hh ha hc ht, start_extendParams j H (b.valid hp),
    passiveTransfer_lift j (h := a • p.1.2) hh, passiveTransfer_dilate_period _ ha]

private theorem eventually_extended (hp : p ∈ b.source) (a : ℝ)
    (hc : extendParams j H p ∈ c.source) (ht : b.time p / a ∈ c.window) :
    ∀ᶠ q : Coords r in 𝓝 p.2, (p.1,q) ∈ b.source ∧
      extendParams j H (p.1,q) ∈ c.source ∧ b.time (p.1,q) / a ∈ c.window := by
  have h₁ : Tendsto (fun q => (p.1, q)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have h₂ : Tendsto (fun q => extendParams j H (p.1,q)) (𝓝 p.2)
      (𝓝 (extendParams j H p)) :=
    tendsto_const_nhds.prodMk_nhds ((includeCoords j r).continuous.tendsto _)
  have h₃ := (((b.contDiffAt_time hp).continuousAt.tendsto.comp h₁).div_const a)
  exact (h₁.eventually (b.isOpen_source.mem_nhds hp)).and
    ((h₂.eventually (c.isOpen_source.mem_nhds hc)).and
      (h₃.eventually (c.isOpen_window.mem_nhds ht)))

/-- Equality of section maps on the shared support holds throughout
a neighbourhood of the base point, even at nonperiodic points. -/
theorem flight_extendParams_eventually (hp : p ∈ b.source)
    (hh : ∀ i, H (j i) = a * p.1.2 i) (ha : a ≠ 0)
    (hc : extendParams j H p ∈ c.source) (ht : b.time p / a ∈ c.window) :
    c.flight (p.1.1,H) ∘ includeCoords j r =ᶠ[𝓝 p.2]
      includeCoords j k ∘ b.flight p.1 := by
  filter_upwards [b.eventually_extended j c hp a hc ht] with q hq
  exact b.map_extendParams j c hq.1 hh ha hq.2.1 hq.2.2

/-- A clock variation also rescales when the support is extended. -/
theorem fderiv_time_extendParams (hp : p ∈ b.source)
    (hh : ∀ i, H (j i) = a * p.1.2 i) (ha : a ≠ 0)
    (hc : extendParams j H p ∈ c.source) (ht : b.time p / a ∈ c.window) (v : Coords r) :
    a * fderiv ℝ c.time (extendParams j H p) (0, includeCoords j r v) =
      fderiv ℝ b.time p (0, v) := by
  have h₁ := (((c.contDiffAt_time hc).differentiableAt (by simp)).hasFDerivAt.comp p.2
    ((hasFDerivAt_prodMk_right (p.1.1,H) (includeCoords j r p.2)).comp p.2
      (includeCoords j r).hasFDerivAt)).const_mul a
  have h₂ := ((b.contDiffAt_time hp).differentiableAt (by simp)).hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right p.1 p.2)
  have he : (fun q => a * c.time (extendParams j H (p.1,q))) =ᶠ[𝓝 p.2]
      fun q => b.time (p.1,q) := by
    filter_upwards [b.eventually_extended j c hp a hc ht] with q hq
    rw [b.time_extendParams j c hq.1 hh ha hq.2.1 hq.2.2, mul_div_cancel₀ _ ha]
  exact DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq he)) v

/-- The internal differential intertwines the two unpadded section
charts. This also proves that no external component is created by an
internal variation. -/
theorem fderiv_flight_extendParams (hp : p ∈ b.source)
    (hh : ∀ i, H (j i) = a * p.1.2 i) (ha : a ≠ 0)
    (hc : extendParams j H p ∈ c.source) (ht : b.time p / a ∈ c.window) :
    (fderiv ℝ (c.flight (p.1.1,H)) (includeCoords j r p.2)).comp (includeCoords j r) =
      (includeCoords j k).comp (fderiv ℝ (b.flight p.1) p.2) := by
  have h₁ := ((c.contDiffAt_flight hc).differentiableAt (by simp)).hasFDerivAt.comp p.2
    (includeCoords j r).hasFDerivAt
  have h₂ := (includeCoords j k).hasFDerivAt.comp p.2
    ((b.contDiffAt_flight hp).differentiableAt (by simp)).hasFDerivAt
  exact h₁.unique (h₂.congr_of_eventuallyEq
    (b.flight_extendParams_eventually j c hp hh ha hc ht))

theorem restrict_fderiv_flight_extendParams (hp : p ∈ b.source)
    (hh : ∀ i, H (j i) = a * p.1.2 i) (ha : a ≠ 0)
    (hc : extendParams j H p ∈ c.source) (ht : b.time p / a ∈ c.window) :
    (restrictCoords j k).comp
      ((fderiv ℝ (c.flight (p.1.1,H)) (includeCoords j r p.2)).comp (includeCoords j r)) =
    fderiv ℝ (b.flight p.1) p.2 := by
  rw [b.fderiv_flight_extendParams j c hp hh ha hc ht]
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    restrictCoords_includeCoords]

end Branch

end Kirchhoff.Modal.Mark
