module

public import Damping.FrictionBlowup
public import Damping.FrictionGraph

@[expose] public section

/-!
# The two changes of time for constant friction

The coefficient of u'' in the physical equation is ε. Dividing that
equation by ε gives g = 1/(2 ε), m(s) = (1+s)/ε in the modal convention.
The damping of the normalized equation is instead δ = 1/(2 √ε).
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace Damping.Friction

open Damping.String Damping.Local

variable {u₀ v₀ : ℕ → ℝ} {u v : ℝ → ℕ → ℝ} {J K : Set ℝ}
  {g : ℕ → ℝ} {m : ℝ → ℝ} {ε k T : ℝ}

def speed (ε : ℝ) : ℝ := (Real.sqrt ε)⁻¹
def delta (ε : ℝ) : ℝ := 1 / (2 * Real.sqrt ε)

/-- The equation in the original physical time, with both zero slots fixed. -/
def Physical (ε : ℝ) (J : Set ℝ) (u₀ v₀ : ℕ → ℝ) (u v : ℝ → ℕ → ℝ) : Prop :=
  u₀ 0 = 0 ∧ v₀ 0 = 0 ∧
    IsSolution Measure.count freq (fun _ => 1 / (2 * ε)) (fun s => (1+s)/ε)
      J 0 u₀ v₀ u v

theorem speed_pos (he : 0 < ε) : 0 < speed ε := by
  unfold speed
  positivity

theorem delta_pos (he : 0 < ε) : 0 < delta ε := by
  unfold delta
  positivity

/-- The unnormalized modal equation ε v' + v + (1+S) n² u = 0, including
the Cauchy data at time zero. -/
theorem physical_modes (he : 0 < ε) (h : Physical ε J u₀ v₀ u v) (n : ℕ) :
    u 0 n = u₀ n ∧ v 0 n = v₀ n ∧
    ∀ t ∈ J, HasDerivWithinAt (fun s => u s n) (v t n) J t ∧
      ∃ b : ℝ, HasDerivWithinAt (fun s => v s n) b J t ∧
        ε * b + v t n + (1 + strain Measure.count freq (u t)) * (n:ℝ)^2 * u t n = 0 := by
  have hn := Measure.ae_count_iff.mp h.2.2.modes n
  refine ⟨hn.initialU, hn.initialV, fun t ht => ⟨hn.du t ht, _, hn.dv t ht, ?_⟩⟩
  simp only [freq, smul_eq_mul]
  field_simp
  ring

/-- Change of time by a linear map preserving the initial point. -/
theorem rescale (h : IsSolution Measure.count freq g m J 0 u₀ v₀ u v)
    (h₀ : 0 ∈ K) (hmap : MapsTo (fun t => k*t) K J) :
    IsSolution Measure.count freq (fun n => k * g n) (fun x => k^2 * m x)
      K 0 u₀ (vel k v₀) (posAt k u) (velAt k v) := by
  refine ⟨h₀, fun t ht => vel_domain k (h.domain _ (hmap ht)), ?_, ?_⟩
  · intro t ht
    have hf : Continuous (fun t : ℝ => k * t) := continuous_const.mul continuous_id
    have hs := hf.continuousWithinAt (x := t) |>.tendsto_nhdsWithin hmap
    have hm := ((h.cont _ (hmap ht)).comp hs).const_mul (1+k^2)
    rw [mul_zero] at hm
    apply squeeze_zero' _ _ hm
    · exact Eventually.of_forall fun s => integral_nonneg fun n => graph_nonneg n _ _
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact graph_diff_vel_le k (h.domain _ (hmap hs)) (h.domain _ (hmap ht))
  · filter_upwards [h.modes] with n hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [posAt, mul_zero] using hn.initialU
    · simp only [velAt, vel, mul_zero, hn.initialV]
    · intro t ht
      have hkt : HasDerivWithinAt (fun s => k * s) k K t := by
        simpa using (hasDerivWithinAt_id t K).const_mul k
      exact (hn.du _ (hmap ht)).scomp t hkt hmap
    · intro t ht
      have hkt : HasDerivWithinAt (fun s => k * s) k K t := by
        simpa using (hasDerivWithinAt_id t K).const_mul k
      have hd := ((hn.dv _ (hmap ht)).comp t hkt hmap).const_mul k
      convert hd using 1
      · rfl
      · simp only [posAt, velAt, vel, smul_eq_mul]
        ring

theorem scale_interval (ε T : ℝ) : T / speed ε = Real.sqrt ε * T := by
  rw [speed, div_inv_eq_mul, mul_comm]

/-- A blow-up solution supplied by the constant-damping case in normalized
time produces a solution of the problem of Ghisi and Gobbino. -/
theorem to_physical (he : 0 < ε) (hT : 0 < T)
    (h : Solves (fun _ => delta ε) (Ico 0 T) u₀ v₀ u v) :
    Physical ε (Ico 0 (Real.sqrt ε * T)) u₀ (vel (speed ε) v₀)
      (posAt (speed ε) u) (velAt (speed ε) v) := by
  refine ⟨h.1, by simp only [vel, h.2.1, mul_zero], ?_⟩
  have hspeed := speed_pos he
  have hs := rescale h.2.2 (show 0 ∈ Ico 0 (T / speed ε) from ⟨le_rfl, div_pos hT hspeed⟩)
    (maps_interval hspeed T)
  have hm : (fun x : ℝ => speed ε ^ 2 * (1+x)) = fun x => (1+x)/ε := by
    funext x
    rw [speed, inv_pow, Real.sq_sqrt he.le, div_eq_mul_inv, mul_comm]
  have hg : speed ε * delta ε = 1 / (2*ε) := by
    rw [speed, delta, one_div, ← mul_inv, ← mul_assoc, mul_comm _ 2, mul_assoc, ← sq,
      Real.sq_sqrt he.le, one_div]
  rw [scale_interval, hm] at hs
  simpa only [hg] using hs

/-- In the reverse direction Z(t)=z(√ε t). This preserves the initial
data in normalized time, including the velocity. -/
theorem to_normalized_global (he : 0 < ε)
    (h : Physical ε (Ici 0) u₀ (vel (speed ε) v₀) u v) :
    Solves (fun _ => delta ε) (Ici 0) u₀ v₀
      (posAt (Real.sqrt ε) u) (velAt (Real.sqrt ε) v) := by
  have hr := Real.sqrt_pos.mpr he
  have hv : vel (Real.sqrt ε) (vel (speed ε) v₀) = v₀ := by
    funext n
    rw [vel, vel, speed, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  refine ⟨h.1, ?_, ?_⟩
  · rw [← hv]
    exact mul_eq_zero_of_right _ h.2.1
  · have hmap : MapsTo (fun t => Real.sqrt ε * t) (Ici 0) (Ici 0) :=
      fun _ ht => mul_nonneg hr.le ht
    have hs := rescale h.2.2 (show 0 ∈ Ici (0:ℝ) from by simp) hmap
    have hm : (fun x : ℝ => Real.sqrt ε ^ 2 * ((1+x)/ε)) = fun x => 1+x := by
      funext x
      rw [Real.sq_sqrt he.le, mul_div_cancel₀ _ he.ne']
    have hg : Real.sqrt ε * (1/(2*ε)) = delta ε := by
      unfold delta
      field_simp
      nlinarith only [Real.sq_sqrt he.le]
    rw [hm, hv] at hs
    simpa only [hg] using hs

end Damping.Friction
