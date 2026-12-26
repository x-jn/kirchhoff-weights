module

public import Damping.FrictionStrong
public import Damping.LogWeightsGevrey
public import Damping.PowersAbsorb
public import Damping.Uniqueness

@[expose] public section

/-!
# Consequences of a normalized blow-up solution for constant friction

The implication uses D-class uniqueness. It rules out a global solution
in the strong class of Ghisi and Gobbino for the scaled data. Existence of
a normalized blow-up solution is an explicit input.
-/

noncomputable section
open Set MeasureTheory
open scoped Topology

namespace Damping.Friction

open Damping.String Damping.Local

variable {u₀ v₀ : ℕ → ℝ} {u v : ℝ → ℕ → ℝ} {ε T : ℝ}
  {J : Set ℝ} {γ : ℝ → ℝ}

theorem smooth_of_gevrey {s : ℝ} {w : ℕ → ℝ} (hs : 0 < s) (h : Gevrey s w) :
    SmoothData w := by
  obtain ⟨r, hr, hw⟩ := h
  intro b hb
  obtain ⟨C, hC, hp⟩ := Powers.absorb_rpow
    (show (0:ℝ) ≤ 4 * b by positivity)
    (show (0:ℝ) < 1/s by positivity)
    (show (0:ℝ) < 2*r by positivity)
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ (hw.mul_left C)
  intro n
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hp n (Nat.cast_nonneg n)) (sq_nonneg _)

theorem string_lipschitz : LipschitzWith 1 (fun s : ℝ => 1 + s) :=
  LipschitzWith.of_dist_le_mul (by intro x y; simp [Real.dist_eq])

/-- The terminal time need only belong to the competing interval.
In particular this excludes any global D-class solution with the same data. -/
theorem no_extension (hγ : ∀ n : ℕ, 0 ≤ γ n)
    (hu : Solves γ (Ico 0 T) u₀ v₀ u v) (hb : Blowup T u v)
    (hJ : J.OrdConnected) (hT : T ∈ J) :
    ¬ ∃ w z, Solves γ J u₀ v₀ w z := by
  rintro ⟨w, z, hw⟩
  have hsub : Ico 0 T ⊆ J := Ico_subset_Icc_self.trans (hJ.out hw.2.2.start hT)
  apply cannot_match hb hT hsub hw.2.2
  have hq := Measure.ae_count_iff.mp (hu.2.2.unique hw.2.2 (measurable_of_countable _)
    (fun n => Nat.cast_nonneg _) hγ string_lipschitz.locallyLipschitz.locallyLipschitzOn
    zero_lt_one (fun _ hs => le_add_of_nonneg_right hs) ordConnected_Ico hJ)
  intro t ht
  exact ⟨funext fun n => (hq n t ⟨ht, hsub ht⟩ ht.1).1,
    funext fun n => (hq n t ⟨ht, hsub ht⟩ ht.1).2⟩

theorem no_global_physical (he : 0 < ε)
    (hu : Solves (fun _ => delta ε) (Ico 0 T) u₀ v₀ u v) (hb : Blowup T u v) :
    ¬ ∃ w z, Physical ε (Ici 0) u₀ (vel (speed ε) v₀) w z := by
  rintro ⟨w,z,h⟩
  exact no_extension (fun _ => (delta_pos he).le) hu hb ordConnected_Ici hb.1.le
    ⟨_, _, to_normalized_global he h⟩

theorem no_global_strong {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (he : 0 < ε) (F : H →ₗᵢ[ℝ] SeqSpace)
    (h : ¬ ∃ w z, Physical ε (Ici 0) u₀ v₀ w z) :
    ¬ ∃ U V W D B A, Strong F ε (Ici 0) u₀ v₀ U V W D B A := by
  rintro ⟨U,V,W,D,B,A,hs⟩
  exact h ⟨_, _, hs.toPhysical he⟩

/-- A single pair for all orders at this ε. This statement does not
exchange the initial data quantifier and the friction parameter. -/
theorem of_normalized (he : 0 < ε)
    (hu : Solves (fun _ => delta ε) (Ico 0 T) u₀ v₀ u v)
    (hg : ∀ s : ℝ, 1 < s → Gevrey s u₀ ∧ Gevrey s v₀)
    (hs : SmoothRealization T u v) (hb : Blowup T u v) :
    let q := vel (speed ε) v₀
    let X := posAt (speed ε) u
    let V := velAt (speed ε) v
    let τ := Real.sqrt ε * T
    (∀ s : ℝ, 1 < s → Gevrey s u₀ ∧ Gevrey s q) ∧
    SmoothData u₀ ∧ SmoothData q ∧ Physical ε (Ico 0 τ) u₀ q X V ∧
    SmoothRealization τ X V ∧ Blowup τ X V ∧
    ¬ ∃ w z, Physical ε (Ici 0) u₀ q w z := by
  have hspeed := speed_pos he
  obtain ⟨hu₂,hv₂⟩ := hg 2 (by norm_num)
  refine ⟨fun s h => ⟨(hg s h).1, gevrey_vel _ (hg s h).2⟩,
    smooth_of_gevrey (by norm_num) hu₂,
    smooth_of_gevrey (by norm_num) (gevrey_vel _ hv₂), to_physical he hb.1 hu,
    ?_, ?_, no_global_physical he hu hb⟩
  · simpa only [scale_interval] using scale_realization hspeed hs
  · simpa only [scale_interval] using scale_blowup hspeed hb

/-- Proposition 3.2 and its logarithmic choice of waits suffice, at
exactly the constant damping selected by ε. -/
theorem of_weighted_counterexample (he : 0 < ε)
    (h : Counterexample (fun _ => delta ε) (LogWeights.weight 0)) :
    ∃ (u₀ v₀ : ℕ → ℝ) (T : ℝ) (u v : ℝ → ℕ → ℝ),
      (∀ s : ℝ, 1 < s → Gevrey s u₀ ∧ Gevrey s v₀) ∧
      SmoothData u₀ ∧ SmoothData v₀ ∧ Physical ε (Ico 0 T) u₀ v₀ u v ∧
      SmoothRealization T u v ∧ Blowup T u v ∧
      ¬ ∃ w z, Physical ε (Ici 0) u₀ v₀ w z := by
  obtain ⟨x,y,τ,X,Y,hxy,hsol,hreal,hb⟩ := h
  have hg (s : ℝ) (hs : 1 < s) : Gevrey s x ∧ Gevrey s y := by
    have hsc : (1:ℝ) / (1 - 2 * 0) < s := by simpa using hs
    obtain ⟨hx,hy⟩ := LogWeights.supercritical_components (σ := 0) (by norm_num)
      hxy s hsc 1 zero_lt_one
    exact ⟨⟨1, zero_lt_one, hx⟩, ⟨1, zero_lt_one, hy⟩⟩
  exact ⟨x, vel (speed ε) y, Real.sqrt ε * τ, posAt (speed ε) X, velAt (speed ε) Y,
    of_normalized he hsol hg hreal hb⟩

end Damping.Friction
