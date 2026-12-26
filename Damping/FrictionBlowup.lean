module

public import Damping.StringDefs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scaling the Dirichlet solution and the entire left limit

The time argument changes by a positive factor k. A velocity changes by the
same factor. Both one-sided estimates for the energy are proved before any
series or limit is taken. In particular no value of a divergent series enters
the proof.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Damping.Friction

open Damping.String

variable {k T : ℝ} {u v : ℝ → ℕ → ℝ}

def vel (k : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℝ := k * w n
def posAt (k : ℝ) (u : ℝ → ℕ → ℝ) (t : ℝ) : ℕ → ℝ := u (k * t)
def velAt (k : ℝ) (v : ℝ → ℕ → ℝ) (t : ℝ) : ℕ → ℝ := vel k (v (k * t))

theorem maps_interval (hk : 0 < k) (T : ℝ) :
    MapsTo (fun t => k * t) (Ico 0 (T / k)) (Ico 0 T) := by
  intro t ht
  exact ⟨mul_nonneg hk.le ht.1, (lt_div_iff₀' hk).mp ht.2⟩

theorem tends_from_left (hk : 0 < k) (T : ℝ) :
    Tendsto (fun t => k * t) (𝓝[<] (T / k)) (𝓝[<] T) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Continuous (fun t : ℝ => k * t) := continuous_const.mul continuous_id
    simpa only [mul_div_cancel₀ _ hk.ne'] using h.continuousWithinAt
      (x := T / k) (s := Iio (T / k)) |>.tendsto
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (lt_div_iff₀' hk).mp ht

theorem gevrey_vel {s : ℝ} {w : ℕ → ℝ} (k : ℝ) (h : Gevrey s w) :
    Gevrey s (vel k w) := by
  obtain ⟨r, hr, hw⟩ := h
  refine ⟨r, hr, (hw.mul_left (k ^ 2)).congr ?_⟩
  intro n
  unfold vel
  ring

theorem smoothData_vel {w : ℕ → ℝ} (k : ℝ) (h : SmoothData w) :
    SmoothData (vel k w) := by
  intro q hq
  refine ((h q hq).mul_left (k ^ 2)).congr ?_
  intro n
  unfold vel
  ring

theorem scaled_bounds (b k : ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    min 1 (k ^ 2) * higherTerm b u v n ≤ higherTerm b u (vel k v) n ∧
    higherTerm b u (vel k v) n ≤ max 1 (k ^ 2) * higherTerm b u v n := by
  have hw : 0 ≤ (n : ℝ) ^ (4 * b) := by positivity
  have hu := sq_nonneg ((n : ℝ) * u n)
  have hv := sq_nonneg (v n)
  unfold higherTerm vel
  rw [mul_pow k]
  constructor
  · rw [mul_left_comm, mul_add]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_of_le_one_left hu (min_le_left _ _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hv)) hw
  · rw [mul_left_comm (max _ _), mul_add (max _ _)]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (le_mul_of_one_le_left hu (le_max_left _ _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hv)) hw

theorem scaled_summable {b : ℝ} {u v : ℕ → ℝ} (k : ℝ)
    (h : Summable (higherTerm b u v)) :
    Summable (higherTerm b u (vel k v)) :=
  Summable.of_nonneg_of_le (fun n => by unfold higherTerm; positivity)
    (fun n => (scaled_bounds b k u v n).2) (h.mul_left (max 1 (k ^ 2)))

theorem scaled_lower {b : ℝ} {u v : ℕ → ℝ} (k : ℝ)
    (h : Summable (higherTerm b u v)) :
    min 1 (k ^ 2) * HigherEnergy b u v ≤ HigherEnergy b u (vel k v) := by
  unfold HigherEnergy
  rw [← tsum_mul_left]
  exact (h.mul_left _).tsum_le_tsum (fun n => (scaled_bounds b k u v n).1)
    (scaled_summable k h)

/-- The two variables have the same nonempty forward interval. Divergence
is a full left limit at the rescaled positive endpoint. -/
theorem scale_blowup (hk : 0 < k) (h : Blowup T u v) :
    Blowup (T / k) (posAt k u) (velAt k v) := by
  have hT := div_pos h.1 hk
  refine ⟨hT, ?_⟩
  intro b hb
  obtain ⟨hs, hlim⟩ := h.2 b hb
  constructor
  · intro t ht
    exact scaled_summable k (hs _ (maps_interval hk T ht))
  · have hmin : 0 < min 1 (k ^ 2) := by positivity
    have hleft := (hlim.comp (tends_from_left hk T)).const_mul_atTop hmin
    refine tendsto_atTop_mono' (𝓝[<] (T / k)) ?_ hleft
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    exact scaled_lower k (hs _ (maps_interval hk T ht))

theorem scale_realization (hk : 0 < k) (h : SmoothRealization T u v) :
    SmoothRealization (T / k) (posAt k u) (velAt k v) := by
  obtain ⟨U, V, hU, hV, hder⟩ := h
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (k * p.1, p.2)
  let A := Ico 0 (T / k) ×ˢ Icc 0 Real.pi
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  have hm : MapsTo f A (Ico 0 T ×ˢ Icc 0 Real.pi) := fun _ h =>
    ⟨maps_interval hk T h.1, h.2⟩
  refine ⟨U ∘ f, fun p => k * (V ∘ f) p, hU.comp hf.contDiffOn hm,
    contDiffOn_const.mul (hV.comp hf.contDiffOn hm), ?_⟩
  intro t ht
  obtain ⟨h₀, hπ, hs⟩ := hder _ (maps_interval hk T ht)
  refine ⟨h₀, hπ, ?_⟩
  intro x hx
  obtain ⟨hd, hu, hv⟩ := hs x hx
  refine ⟨?_, hu, ?_⟩
  · have hkt : HasDerivWithinAt (fun a => k * a) k (Ico 0 (T / k)) t := by
      simpa using (hasDerivWithinAt_id t (Ico 0 (T / k))).const_mul k
    have he := hd.comp t hkt (maps_interval hk T)
    simpa only [Function.comp_def, f, mul_comm] using he
  · convert hv.mul_left k using 1
    funext n
    exact mul_assoc k (v (k * t) n) (basis n x)
    rfl

end Damping.Friction
