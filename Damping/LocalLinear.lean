module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Damping.LocalDefs

@[expose] public section

/-!
# A compact-interval flow for homogeneous Lipschitz ODEs

The local existence theorem in Mathlib is applied on a dyadic subdivision.
The radius for each restart can grow with the initial norm. The step size
only depends on the uniform Lipschitz bound, so this reaches every finite
endpoint.
-/

noncomputable section

open Set Filter Metric
open scoped NNReal Topology

namespace Damping.Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b d : ℝ} {f : ℝ → E → E} {K : ℝ≥0}

/-- Passing from a two-sided derivative on a closed time interval to a
right derivative at every point before the terminal time. -/
theorem right_deriv {u : ℝ → E} {t : ℝ} {v : E}
    (hu : HasDerivWithinAt u v (Icc a b) t) (ht : t ∈ Ico a b) :
    HasDerivWithinAt u v (Ici t) t :=
  hu.mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

/-- Pasting two classical pieces across a junction. The two one-sided derivatives
agree there because both use the same vector field. -/
theorem deriv_paste (had : a ≤ d) (hdb : d ≤ b) {u v : ℝ → E}
    (hu : ∀ t ∈ Icc a d, HasDerivWithinAt u (f t (u t)) (Icc a d) t)
    (hv : ∀ t ∈ Icc d b, HasDerivWithinAt v (f t (v t)) (Icc d b) t)
    (hj : u d = v d) :
    let w := fun t => if t ≤ d then u t else v t
    ∀ t ∈ Icc a b, HasDerivWithinAt w (f t (w t)) (Icc a b) t := by
  intro w
  have hleft (t : ℝ) (ht : t ∈ Icc a d) :
      HasDerivWithinAt w (f t (w t)) (Icc a d) t := by
    have heq : EqOn w u (Icc a d) := fun _ h => ite_eq_left h.2
    rw [heq ht]
    exact (hu t ht).congr_of_mem (fun _ h => heq h) ht
  have hright (t : ℝ) (ht : t ∈ Icc d b) :
      HasDerivWithinAt w (f t (w t)) (Icc d b) t := by
    have heq : EqOn w v (Icc d b) := by
      intro s hs
      rcases hs.1.eq_or_lt with rfl | h
      · exact (ite_eq_left le_rfl).trans hj
      · exact ite_eq_right h.not_ge
    rw [heq ht]
    exact (hv t ht).congr_of_mem (fun _ h => heq h) ht
  intro t ht
  rcases lt_trichotomy t d with hlt | heq | hgt
  · exact (hleft t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio d, Iio_mem_nhds hlt, fun _ h => ⟨h.2.1, le_of_lt h.1⟩⟩)
  · subst t
    rw [← Icc_union_Icc_eq_Icc had hdb]
    exact (hleft d ⟨had, le_rfl⟩).union (hright d ⟨le_rfl, hdb⟩)
  · exact (hright t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Ioi d, Ioi_mem_nhds hgt, fun _ h => ⟨le_of_lt h.1, h.2.2⟩⟩)

variable [CompleteSpace E]

private theorem small_flow (hab : a ≤ b)
    (hLip : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hcont : ∀ x, ContinuousOn (fun t => f t x) (Icc a b))
    (hzero : ∀ t ∈ Icc a b, f t 0 = 0)
    (hsmall : 2 * (K : ℝ) * (b - a) ≤ 1) (z : E) :
    ∃ u : ℝ → E, u a = z ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt u (f t (u t)) (Icc a b) t := by
  let R : ℝ≥0 := ‖z‖₊
  let L := 2 * K * R
  let t₀ : Icc a b := ⟨a, le_rfl, hab⟩
  have hp : IsPicardLindelof f t₀ z R 0 L K := by
    refine ⟨fun t ht => (hLip t ht).lipschitzOnWith, fun x _ => hcont x, ?_, ?_⟩
    · intro t ht x hx
      have hx' : ‖x - z‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hx
      have hn : ‖x‖ ≤ 2 * (R : ℝ) := by
        have hz : ‖z‖ = R := rfl
        linarith only [norm_le_insert' x z, hx', hz]
      calc
        _ ≤ (K : ℝ) * ‖x‖ := (hLip t ht).norm_le_mul (hzero t ht) x
        _ ≤ (K : ℝ) * (2 * (R : ℝ)) := mul_le_mul_of_nonneg_left hn K.2
        _ = L := by simp [L]; ring
    · rw [NNReal.coe_zero, sub_zero]
      change (L : ℝ) * max (b - a) (a - a) ≤ R
      rw [sub_self, max_eq_left (sub_nonneg.mpr hab)]
      calc
        _ = 2 * (K : ℝ) * (b - a) * R := by simp [L]; ring
        _ ≤ 1 * (R : ℝ) := mul_le_mul_of_nonneg_right hsmall R.2
        _ = R := one_mul _
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private theorem subdivided_flow (n : ℕ) (hab : a ≤ b)
    (hLip : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hcont : ∀ x, ContinuousOn (fun t => f t x) (Icc a b))
    (hzero : ∀ t ∈ Icc a b, f t 0 = 0)
    (hsmall : 2 * (K : ℝ) * (b - a) ≤ 2 ^ n) (z : E) :
    ∃ u : ℝ → E, u a = z ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt u (f t (u t)) (Icc a b) t := by
  induction n generalizing a b z with
  | zero => exact small_flow hab hLip hcont hzero (by simpa using hsmall) z
  | succ n ih =>
    let d := (a + b) / 2
    have had : a ≤ d := by unfold d; linarith
    have hdb : d ≤ b := by unfold d; linarith
    have hL : Icc a d ⊆ Icc a b := Icc_subset_Icc_right hdb
    have hR : Icc d b ⊆ Icc a b := Icc_subset_Icc_left had
    rw [pow_succ] at hsmall
    obtain ⟨u, hu, hdu⟩ := ih had (fun t ht => hLip t (hL ht))
      (fun x => (hcont x).mono hL) (fun t ht => hzero t (hL ht))
      (by unfold d; linarith only [hsmall]) z
    obtain ⟨v, hv, hdv⟩ := ih hdb (fun t ht => hLip t (hR ht))
      (fun x => (hcont x).mono hR) (fun t ht => hzero t (hR ht))
      (by unfold d; linarith only [hsmall]) (u d)
    exact ⟨fun t => if t ≤ d then u t else v t, (ite_eq_left had).trans hu,
      deriv_paste had hdb hdu hdv hv.symm⟩

/-- A global-in-space Lipschitz field vanishing at zero has a flow on
every compact interval where its Lipschitz constant is uniform. -/
theorem homogeneous_flow (hab : a ≤ b)
    (hLip : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hcont : ∀ x, ContinuousOn (fun t => f t x) (Icc a b))
    (hzero : ∀ t ∈ Icc a b, f t 0 = 0) (z : E) :
    ∃ u : ℝ → E, u a = z ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt u (f t (u t)) (Icc a b) t := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * (K : ℝ) * (b - a)) (by norm_num : (1 : ℝ) < 2)
  exact subdivided_flow n hab hLip hcont hzero hn.le z

end Damping.Local
