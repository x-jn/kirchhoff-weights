module

public import Kirchhoff.Dynamics.TracePersistence
public import Kirchhoff.Slow.GroupInverse

@[expose] public section

/-!
# Transverse connections from the bounded-variation test

At either end, contractive rows force the indicated half-line projection
to be injective. A bounded backward trace at the next mark is an image
of one at the preceding mark, hence its dimension cannot increase. The
bounded inverse then forces equality in both dimension estimates. The
argument does not require estimates on inverses of individual steps.
-/

noncomputable section

open Filter Function Set Module
open scoped BoundedContinuousFunction Topology ContDiff
open Kirchhoff.Dichotomy

namespace Kirchhoff.Slow.SplitInverse

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace ℝ X] [NormedSpace ℝ Y]
  {A : ℤ → Op (X × Y)} {E : Frame (X × Y)} {u : Op X} {q : ℝ}

private theorem zero_of_rows {s : Set ℤ} {z : ℤ → X × Y} {C : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) (hb : ∀ n, ‖z n‖ ≤ C)
    (hr : ∀ n ∈ s, n+1 ∈ s → RowsAt (A n) E u q)
    (he : ∀ n ∈ s, n+1 ∈ s → z (n+1) = A n (z n))
    (hf : ∀ n ∈ s, n+1 ∉ s → (E.symm (z n)).1 = 0)
    (hg : ∀ n ∈ s, n-1 ∉ s → (E.symm (z n)).2 = 0) :
    ∀ n ∈ s, z n = 0 := by
  classical
  let x : Paths (X × Y) := .ofNormedAddCommGroupDiscrete
    (fun n => if n ∈ s then E.symm (z n) else 0)
    (‖E.symm.toContinuousLinearMap‖ * C) (fun n => by
      split
      · exact E.symm.toContinuousLinearMap.le_opNorm_of_le (hb n)
      · rw [norm_zero]
        exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hb n)))
  have xin (n : ℤ) (hn : n ∈ s) : x n = E.symm (z n) := ite_eq_left hn
  have step (n : ℤ) (hn : n ∈ s) (hn' : n+1 ∈ s) :
      E.symm (A n (E (x n))) = x (n+1) := by
    rw [xin n hn, xin _ hn', E.apply_symm_apply, he n hn hn']
  have hq0 : 0 ≤ q * ‖x‖ := mul_nonneg hq (norm_nonneg _)
  have hx : ‖x‖ ≤ q * ‖x‖ := by
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro n
    by_cases hn : n ∈ s
    · rw [Prod.norm_def, max_le_iff]
      constructor
      · by_cases h : n+1 ∈ s
        · have h₁ := (hr n hn h (x n) (x (n+1))).1
          rw [step n hn h, sub_self, map_zero, add_zero] at h₁
          exact h₁.trans (mul_le_mul_of_nonneg_left
            (max_le (x.norm_coe_le_norm _) (x.norm_coe_le_norm _)) hq)
        · rwa [xin n hn, hf n hn h, norm_zero]
      · by_cases h : n-1 ∈ s
        · have h' : n-1+1 ∈ s := by rwa [sub_add_cancel]
          have h₂ := (hr (n-1) h h' (x (n-1)) 0).2
          rw [step (n-1) h h', sub_add_cancel] at h₂
          exact h₂.trans (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm _) hq)
        · rwa [xin n hn, hg n hn h, norm_zero]
    · rwa [show x n = 0 from ite_eq_right hn, norm_zero]
  have van : x = 0 := by
    by_contra h
    exact (not_lt_of_ge hx) (mul_lt_of_lt_one_left (norm_pos_iff.mpr h) hq1)
  intro n hn
  apply E.symm.injective
  rw [map_zero, ← xin n hn, van]
  rfl

theorem backward_rank_antitone [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (A : ℤ → Op (X × Y)) : Antitone (fun n => finrank ℝ (backward A n)) := by
  apply antitone_int_of_succ_le
  intro n
  have hm : backward A (n+1) ≤ (backward A n).map (A n).toLinearMap := by
    rintro _ ⟨z,C,rfl,hb,he⟩
    refine Submodule.mem_map.mpr ⟨z n,⟨z,C,rfl,hb,?_⟩,(he n (show n < n+1 by omega)).symm⟩
    intro i hi
    exact he i (lt_trans (show i < n from hi) (show n < n+1 by omega))
  exact (Submodule.finrank_mono hm).trans (Submodule.finrank_map_le _ _)

theorem rank_left [FiniteDimensional ℝ X] (hl : SaddleEnd A atBot) :
    ∀ᶠ n in atBot, finrank ℝ (backward A n) ≤ finrank ℝ X := by
  obtain ⟨T,E,u,s,hA,hu,hs,hd⟩ := hl
  obtain ⟨q,hq,hq1,hr⟩ := eventually_rows hA E hu hs hd
  obtain ⟨m,hm⟩ := eventually_atBot.mp hr
  filter_upwards [eventually_le_atBot m] with n hn
  let P := (LinearMap.fst ℝ X Y).comp
    (E.symm.toLinearEquiv.toLinearMap.comp (backward A n).subtype)
  apply LinearMap.finrank_le_finrank_of_injective (f := P)
  rw [injective_iff_map_eq_zero]
  rintro ⟨_,z,C,rfl,hb,he⟩ hz
  apply Subtype.ext
  refine zero_of_rows (s := Iic n) (A := A) (E := E) (u := u)
    hq hq1 hb ?_ ?_ ?_ ?_ n (show n ≤ n from le_rfl)
  · exact fun i hi _ => hm i (le_trans (show i ≤ n from hi) hn)
  · intro i _ hi
    exact he i (show i < n by change i+1 ≤ n at hi; omega)
  · intro i hi hj
    have : i = n := by simp only [mem_Iic] at hi hj; omega
    subst i
    exact hz
  · intro i hi hj
    simp only [mem_Iic] at hi hj
    omega

theorem rank_right [FiniteDimensional ℝ Y] (hr : SaddleEnd A atTop) :
    ∀ᶠ n in atTop, finrank ℝ (forward A n) ≤ finrank ℝ Y := by
  obtain ⟨T,E,u,s,hA,hu,hs,hd⟩ := hr
  obtain ⟨q,hq,hq1,hr⟩ := eventually_rows hA E hu hs hd
  obtain ⟨m,hm⟩ := eventually_atTop.mp hr
  filter_upwards [eventually_ge_atTop m] with n hn
  let P := (LinearMap.snd ℝ X Y).comp
    (E.symm.toLinearEquiv.toLinearMap.comp (forward A n).subtype)
  apply LinearMap.finrank_le_finrank_of_injective (f := P)
  rw [injective_iff_map_eq_zero]
  rintro ⟨_,z,C,rfl,hb,he⟩ hz
  apply Subtype.ext
  refine zero_of_rows (s := Ici n) (A := A) (E := E) (u := u)
    hq hq1 hb ?_ ?_ ?_ ?_ n (show n ≤ n from le_rfl)
  · exact fun i hi _ => hm i (le_trans hn (show n ≤ i from hi))
  · exact fun i hi _ => he i hi
  · intro i hi hj
    simp only [mem_Ici] at hi hj
    omega
  · intro i hi hj
    have : i = n := by simp only [mem_Ici] at hi hj; omega
    subst i
    exact hz

/-- The splitting dimension is constant at all marks, even if the
individual step derivatives have not been inverted. -/
theorem trace_dimensions [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K : ℝ}
    (hl : SaddleEnd A atBot) (hr : SaddleEnd A atTop)
    (hi : Bilateral.HasInverse A (fun _ => 1) K) (k : ℤ) :
    finrank ℝ (forward A k) = finrank ℝ Y ∧ finrank ℝ (backward A k) = finrank ℝ X := by
  obtain ⟨n,hn,hp⟩ := ((rank_left hl).and (eventually_le_atBot k)).exists
  obtain ⟨m,hm,ht⟩ := ((rank_right hr).and (eventually_ge_atTop k)).exists
  have h₁ : finrank ℝ (backward A k) ≤ finrank ℝ X :=
    (backward_rank_antitone A hp).trans hn
  have h₂ : finrank ℝ (backward A m) ≤ finrank ℝ (backward A k) :=
    backward_rank_antitone A ht
  have h₃ := Submodule.finrank_add_eq_of_isCompl (isCompl_of_inverse hi m)
  have h₄ := Submodule.finrank_add_eq_of_isCompl (isCompl_of_inverse hi k)
  rw [finrank_prod] at h₃ h₄
  omega

end Kirchhoff.Slow.SplitInverse

namespace Kirchhoff.Slow.Endpoint

variable {I : Type*} [Fintype I] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {M : I → P × Phase → Phase} {p : P} {c : ℤ → I}
    {D : I → Set (P × Phase)} {x : ℤ →ᵇ Phase} {A : ℤ → Matrix₄} {T₁ T₂ : Matrix₄}

/-- In any smooth local coordinates on the four-dimensional section,
once the two derivative limits are split, the sole linear test needed
on the connecting orbit is absence of a bounded nonzero variation. -/
theorem NoKernel.transverse (hk : NoKernel A)
    (h₁ : Tendsto A atBot (𝓝 T₁)) (s₁ : Split T₁)
    (h₂ : Tendsto A atTop (𝓝 T₂)) (s₂ : Split T₂)
    (hM : ∀ i, ContDiffOn ℝ ∞ (M i) (D i))
    (hD : ∀ i, IsOpen (D i))
    (hsub : ∀ i, closure ((fun n => (p,x n)) '' {n | c n = i}) ⊆ D i)
    (hx : ∀ n, x (n+1) = M (c n) (p,x n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,x n) (0,v) = A n v) :
    ∃ ρ > (0 : ℝ), ∀ k,
      TransverseTraces (fun n y => M (c n) (p,y))
        (fun n => {y | (p,y) ∈ D (c n)}) x k (forward A k) (backward A k) ρ ∧
      finrank ℝ (forward A k) = 2 ∧ finrank ℝ (backward A k) = 2 := by
  obtain ⟨_,_,hi⟩ := hk.hasInverse h₁ s₁ h₂ s₂
  obtain ⟨ρ,hρ,ht⟩ := transverse_local hM hD hsub hx hA hi
  refine ⟨ρ,hρ,fun k => ⟨ht k,?_⟩⟩
  have d := SplitInverse.trace_dimensions (s₁.end_of_tendsto h₁) (s₂.end_of_tendsto h₂) hi k
  simpa only [Hyperbolic.Plane, finrank_prod, finrank_self, one_add_one_eq_two] using d

open Matching

private theorem sample_rows {s : Partition} {z : ℤ → Phase} (k : ℤ)
    (hz : ∀ i, s.start k ≤ i → i < s.start (k+1) → z (i+1) = A i (z i)) :
    z (s.start (k+1)) = grouped s A k (z (s.start k)) := by
  have h (n : ℕ) (hn : n ≤ s.length k) :
      z (s.start k + n) = product (fun j => A (s.start k + j)) n (z (s.start k)) := by
    induction n with
    | zero => simp [product]
    | succ n ih =>
      have hb := s.at_end k
      rw [Nat.cast_succ, ← add_assoc, hz _ (by omega) (by omega), ih (by omega), product]
      rfl
  rw [← s.at_end, h _ le_rfl]
  rfl

theorem backward_sample (s : Partition) (A : ℤ → Matrix₄) (k : ℤ) :
    backward A (s.start k) ≤ backward (grouped s A) k := by
  rintro _ ⟨z,C,rfl,hb,he⟩
  refine ⟨z ∘ s.start,C,rfl,fun i => hb _,?_⟩
  intro i hi
  apply sample_rows
  intro j _ hj
  apply he j
  exact hj.trans_le (s.strict.monotone (by change i < k at hi; omega))

theorem forward_sample (s : Partition) (A : ℤ → Matrix₄) (k : ℤ) :
    forward A (s.start k) ≤ forward (grouped s A) k := by
  rintro _ ⟨z,C,rfl,hb,he⟩
  refine ⟨z ∘ s.start,C,rfl,fun i => hb _,?_⟩
  intro i hi
  apply sample_rows
  intro j hj _
  apply he j
  exact (s.strict.monotone (show k ≤ i from hi)).trans hj

/-- The rank test at grouped limits implies two stable and two unstable
directions at every elementary hit, including hits inside the middle group.
No common period and no bounds on inverses of the individual steps enter. -/
theorem group_dimensions {s : Partition} {K : ℝ}
    (h₁ : Tendsto (grouped s A) atBot (𝓝 T₁)) (s₁ : Split T₁)
    (h₂ : Tendsto (grouped s A) atTop (𝓝 T₂)) (s₂ : Split T₂)
    (hi : Bilateral.HasInverse A (fun _ => 1) K) (k : ℤ) :
    finrank ℝ (forward A k) = 2 ∧ finrank ℝ (backward A k) = 2 := by
  have hl := SplitInverse.rank_left (s₁.end_of_tendsto h₁)
  have hr := SplitInverse.rank_right (s₂.end_of_tendsto h₂)
  obtain ⟨b,hb,hb'⟩ := s.cover k
  obtain ⟨n,hn,hp⟩ := (hl.and (eventually_le_atBot b)).exists
  obtain ⟨m,hm,ht⟩ := (hr.and (eventually_ge_atTop (b+1))).exists
  have h₁' : finrank ℝ (backward A k) ≤ finrank ℝ Hyperbolic.Plane :=
    ((SplitInverse.backward_rank_antitone A ((s.strict.monotone hp).trans hb)).trans
      (Submodule.finrank_mono (backward_sample s A n))).trans hn
  have h₂' : finrank ℝ (forward A (s.start m)) ≤ finrank ℝ Hyperbolic.Plane :=
    (Submodule.finrank_mono (forward_sample s A m)).trans hm
  have h₃ : finrank ℝ (backward A (s.start m)) ≤ finrank ℝ (backward A k) :=
    SplitInverse.backward_rank_antitone A (hb'.le.trans (s.strict.monotone ht))
  have h₄ := Submodule.finrank_add_eq_of_isCompl (isCompl_of_inverse hi (s.start m))
  have h₅ := Submodule.finrank_add_eq_of_isCompl (isCompl_of_inverse hi k)
  have hP : finrank ℝ Hyperbolic.Plane = 2 := by simp [Hyperbolic.Plane, finrank_prod]
  have hQ : finrank ℝ Phase = 4 := by unfold Phase; rw [finrank_prod,hP]
  rw [hP] at h₁' h₂'
  rw [hQ] at h₄ h₅
  omega

/-- Split grouped limits and the elementary inverse give smooth continuation
with true transverse local branches at all elementary marks. -/
theorem persistent_of_group_limits {s : Partition} {K : ℝ}
    (h₁ : Tendsto (grouped s A) atBot (𝓝 T₁)) (s₁ : Split T₁)
    (h₂ : Tendsto (grouped s A) atTop (𝓝 T₂)) (s₂ : Split T₂)
    (hi : Bilateral.HasInverse A (fun _ => 1) K)
    (hM : ∀ i, ContDiffOn ℝ ∞ (M i) (D i))
    (hD : ∀ i, IsOpen (D i))
    (hsub : ∀ i, closure ((fun n => (p,x n)) '' {n | c n = i}) ⊆ D i)
    (hx : ∀ n, x (n+1) = M (c n) (p,x n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,x n) (0,v) = A n v) :
    PersistentTraces M D p c x 2 2 :=
  persistent_of_dimensions hM hD hsub hx hA hi (group_dimensions h₁ s₁ h₂ s₂ hi)

/-- At already sampled marks the sole linear test in addition to hyperbolic
limits is absence of a nonzero bounded full variation. -/
theorem NoKernel.transverse_continuation (hk : NoKernel A)
    (h₁ : Tendsto A atBot (𝓝 T₁)) (s₁ : Split T₁)
    (h₂ : Tendsto A atTop (𝓝 T₂)) (s₂ : Split T₂)
    (hM : ∀ i, ContDiffOn ℝ ∞ (M i) (D i))
    (hD : ∀ i, IsOpen (D i))
    (hsub : ∀ i, closure ((fun n => (p,x n)) '' {n | c n = i}) ⊆ D i)
    (hx : ∀ n, x (n+1) = M (c n) (p,x n))
    (hA : ∀ n v, fderiv ℝ (M (c n)) (p,x n) (0,v) = A n v) :
    PersistentTraces M D p c x 2 2 := by
  obtain ⟨_,_,hi⟩ := hk.hasInverse h₁ s₁ h₂ s₂
  apply persistent_of_dimensions hM hD hsub hx hA hi
  intro k
  have d := SplitInverse.trace_dimensions (s₁.end_of_tendsto h₁) (s₂.end_of_tendsto h₂) hi k
  simpa only [Hyperbolic.Plane, finrank_prod, finrank_self, one_add_one_eq_two] using d

end Kirchhoff.Slow.Endpoint
