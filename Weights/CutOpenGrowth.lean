module

public import Kirchhoff.Dynamics.Hyperbolic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public section

/-!
# Openness for samples on two hyperbolic tails

Consecutive unimodular steps close to one hyperbolic matrix yield a
strict three-point inequality for the sampled norms, in either time
orientation. A bounded sequence satisfying that inequality has no
strict rise on the tail. The absence of a strict rise forces geometric
decay there. Thus triviality of the two-ended decaying kernel at the
base parameter gives a finite open test on the compact unit sphere.
-/

noncomputable section

namespace Kirchhoff.Weights.CutOpen

open Filter Topology Hyperbolic

abbrev Op := Plane →L[ℝ] Plane

/-- Cayley–Hamilton with a defect for the difference of successive steps. -/
theorem three_point {A B : Op} {x y z : Plane}
    (hA : Area A) (h₁ : A x = y) (h₂ : B y = z) :
    (|tr A| - ‖A - B‖) * ‖y‖ ≤ ‖x‖ + ‖z‖ := by
  have h : tr A • y = ((A - B) y + z) + x := by
    rw [← h₂, show (A - B) y = A y - B y from rfl, sub_add_cancel, ← h₁, hA.cayley,
      sub_add_cancel]
  have k := (norm_add_le ((A - B) y + z) x).trans
    (add_le_add_left ((norm_add_le ((A - B) y) z).trans
      (add_le_add_left ((A - B).le_opNorm y) _)) _)
  rw [← h, norm_smul, Real.norm_eq_abs] at k
  linarith

def Decay (Y : ℕ → Op) (v : Plane) : Prop :=
  ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ n : ℕ, ‖Y n v‖ ≤ C * r ^ n

def Bounded (Y : ℕ → Op) (v : Plane) : Prop :=
  ∃ C : ℝ, ∀ n, ‖Y n v‖ ≤ C

def Rise (N : ℕ) (Y : ℕ → Op) (v : Plane) : Prop :=
  ∃ n ≥ N, ‖Y n v‖ < ‖Y (n + 1) v‖

def Gap (N : ℕ) (q : ℝ) (Y : ℕ → Op) : Prop :=
  ∀ n ≥ N, ∀ v, q * ‖Y (n + 1) v‖ ≤ ‖Y n v‖ + ‖Y (n + 2) v‖

section Gap

variable {N : ℕ} {q : ℝ} {Y : ℕ → Op} {v : Plane}

/-- A strict rise would force at least linear growth on the tail. -/
theorem Gap.no_rise (h : Gap N q Y) (hq : 2 < q) (hb : Bounded Y v) : ¬ Rise N Y v := by
  rintro ⟨n, hn, hr⟩
  obtain ⟨C, hC⟩ := hb
  let δ := ‖Y (n + 1) v‖ - ‖Y n v‖
  have hδ : 0 < δ := sub_pos.mpr hr
  have hg (k : ℕ) :
      (k : ℝ) * δ ≤ ‖Y (n + k) v‖ ∧ δ ≤ ‖Y (n + k + 1) v‖ - ‖Y (n + k) v‖ := by
    induction k with
    | zero => exact ⟨by simp, le_rfl⟩
    | succ k ih =>
      have hh := h (n + k) (hn.trans (Nat.le_add_right _ _)) v
      have hm := mul_le_mul_of_nonneg_right hq.le (norm_nonneg (Y (n + k + 1) v))
      rw [Nat.cast_succ, Nat.add_succ]
      constructor
      · linarith [ih.1, ih.2]
      · change δ ≤ ‖Y (n + k + 2) v‖ - ‖Y (n + k + 1) v‖
        linarith [ih.2]
  obtain ⟨k,hk⟩ := exists_nat_gt (C / δ)
  exact ((div_lt_iff₀ hδ).mp hk).not_ge ((hg k).1.trans (hC _))

/-- Without a rise, the strict three-point inequality forces a fixed
contraction factor at every step after the common threshold. -/
theorem Gap.decay (h : Gap N q Y) (hq : 2 < q) (hr : ¬ Rise N Y v) : Decay Y v := by
  let r := (q - 1)⁻¹
  have hq' : 1 < q - 1 := by linarith
  have hp : 0 < q - 1 := by linarith
  have ht : 0 < r := inv_pos.mpr hp
  let C := ∑ i ∈ Finset.range (N+1), ‖Y i v‖ / r ^ i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => by positivity
  have hb (n : ℕ) (hn : n ≤ N) : ‖Y n v‖ ≤ C * r ^ n := by
    apply (div_le_iff₀ (pow_pos ht n)).mp
    exact Finset.single_le_sum (f := fun i => ‖Y i v‖ / r ^ i)
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  refine ⟨C,r,hC,ht.le,inv_lt_one_of_one_lt₀ hq',fun n => ?_⟩
  induction n with
  | zero => exact hb 0 (Nat.zero_le _)
  | succ n ih =>
    rcases lt_or_ge n N with hn | hn
    · exact hb _ hn
    have hs : ‖Y (n + 2) v‖ ≤ ‖Y (n + 1) v‖ :=
      le_of_not_gt fun hh => hr ⟨n+1, Nat.le_succ_of_le hn, hh⟩
    have he : (q - 1) * ‖Y (n + 1) v‖ ≤ ‖Y n v‖ := by linarith [h n hn v]
    rw [pow_succ, ← mul_assoc, mul_comm _ r]
    exact (le_inv_mul_iff₀ hp).mpr (he.trans ih)

theorem Bounded.smul (hb : Bounded Y v) (c : ℝ) : Bounded Y (c • v) := by
  obtain ⟨C,h⟩ := hb
  refine ⟨‖c‖ * C, fun n => ?_⟩
  rw [map_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (h n) (norm_nonneg c)

end Gap

variable {X : Type*} [TopologicalSpace X] {a : X} {Y Z : X → ℕ → Op}

/-- A uniform three-point estimate on a neighborhood of the base point. -/
def Tail (Y : X → ℕ → Op) (a : X) : Prop :=
  ∃ (N : ℕ) (q : ℝ), 2 < q ∧ ∀ᶠ b in 𝓝 a, Gap N q (Y b)

/-- Both adjacent matrices converge jointly in the parameter and the
return index. Either chronological orientation is allowed. -/
theorem tail_of_limit {A B : X × ℕ → Op} {M : Op}
    (hA : Tendsto A (𝓝 a ×ˢ atTop) (𝓝 M))
    (hB : Tendsto B (𝓝 a ×ˢ atTop) (𝓝 M))
    (ht : 2 < |tr M|)
    (hc : ∀ᶠ p in 𝓝 a ×ˢ (atTop : Filter ℕ), Area (A p) ∧
      ∀ v, (A p (Y p.1 p.2 v) = Y p.1 (p.2 + 1) v ∧
             B p (Y p.1 (p.2 + 1) v) = Y p.1 (p.2 + 2) v) ∨
           (A p (Y p.1 (p.2 + 2) v) = Y p.1 (p.2 + 1) v ∧
             B p (Y p.1 (p.2 + 1) v) = Y p.1 p.2 v)) :
    Tail Y a := by
  obtain ⟨q,hq,hq'⟩ := exists_between ht
  have htr : Continuous (fun L : Op => tr L) :=
    (continuous_id.clm_apply (continuous_const (y := e₁))).fst.add
      (continuous_id.clm_apply (continuous_const (y := e₂))).snd
  have hd : Tendsto (fun p => |tr (A p)| - ‖A p - B p‖)
      (𝓝 a ×ˢ atTop) (𝓝 |tr M|) := by
    simpa only [Function.comp_def, sub_self, norm_zero, sub_zero] using
      ((htr.tendsto M).comp hA).abs.sub (hA.sub hB).norm
  obtain ⟨u,hu,s,hs,h⟩ := eventually_prod_iff.mp ((hd.eventually (lt_mem_nhds hq')).and hc)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  refine ⟨N,q,hq,hu.mono fun b hb n hn v => ?_⟩
  obtain ⟨hgt,ha,hv⟩ := h hb (hN n hn)
  refine (mul_le_mul_of_nonneg_right hgt.le (norm_nonneg _)).trans ?_
  rcases hv v with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact three_point ha h₁ h₂
  · rw [add_comm ‖Y b n v‖]
    exact three_point ha h₁ h₂

private theorem persist {N : ℕ} {v : Plane}
    (hy : ∀ n, ContinuousAt (fun b => Y b n) a)
    (h : Rise N (Y a) v) :
    ∀ᶠ p : X × Plane in 𝓝 (a,v), Rise N (Y p.1) p.2 := by
  obtain ⟨n,hn,hlt⟩ := h
  have hc (k : ℕ) : ContinuousAt (fun p : X × Plane => ‖Y p.1 k p.2‖) (a,v) :=
    by
      have hky : ContinuousAt (fun p : X × Plane => Y p.1 k) (a,v) :=
        (hy k).comp (f := Prod.fst) (x := (a,v)) continuousAt_fst
      exact (hky.clm_apply continuousAt_snd).norm
  exact ((hc n).tendsto.eventually_lt (hc (n + 1)).tendsto hlt).mono
    fun p hp => ⟨n, hn, hp⟩

/-- If the base parameter has no nonzero solution decaying geometrically
on both tails, nearby parameters have no nonzero bounded solution. -/
theorem persists (hY : Tail Y a) (hZ : Tail Z a)
    (hy : ∀ n, ContinuousAt (fun b => Y b n) a)
    (hz : ∀ n, ContinuousAt (fun b => Z b n) a)
    (hk : ∀ v, Decay (Y a) v → Decay (Z a) v → v = 0) :
    ∀ᶠ b in 𝓝 a, ∀ v, Bounded (Y b) v → Bounded (Z b) v → v = 0 := by
  obtain ⟨N,q,hq,hN⟩ := hY
  obtain ⟨M,r,hr,hM⟩ := hZ
  let S := {p : X × Plane | Rise N (Y p.1) p.2 ∨ Rise M (Z p.1) p.2}
  have hS : ({a} : Set X) ×ˢ Metric.sphere (0 : Plane) 1 ⊆ interior S := by
    rintro ⟨b,v⟩ ⟨hb,hv⟩
    change b = a at hb
    subst b
    apply mem_interior_iff_mem_nhds.mpr
    by_cases h₁ : Rise N (Y a) v
    · exact (persist hy h₁).mono fun _ hp => Or.inl hp
    by_cases h₂ : Rise M (Z a) v
    · exact (persist hz h₂).mono fun _ hp => Or.inr hp
    have he := hk v (hN.self_of_nhds.decay hq h₁) (hM.self_of_nhds.decay hr h₂)
    simp [he] at hv
  obtain ⟨u,w,hu,_,hau,hsw,huv⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0 : Plane) 1) isOpen_interior hS
  filter_upwards [hN,hM,hu.mem_nhds (hau (Set.mem_singleton a))] with b h₁ h₂ hb
  intro v hY hZ
  by_contra hv
  have hnorm : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hm : (‖v‖⁻¹ : ℝ) • v ∈ Metric.sphere (0 : Plane) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, hnorm]
  have h : (b,(‖v‖⁻¹ : ℝ) • v) ∈ S := interior_subset (huv ⟨hb, hsw hm⟩)
  exact h.elim (h₁.no_rise hq (hY.smul _)) (h₂.no_rise hr (hZ.smul _))

end Kirchhoff.Weights.CutOpen
