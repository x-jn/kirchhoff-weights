module

public import Damping.SpectralEvolution
public import Damping.SpectralWindows

@[expose] public section

/-!
# Polynomially bounded multipliers of rapidly convergent packets

At a fixed time-dependent coefficient the equations are invariant
under a fixed spectral multiplier. This includes each nonnegative
power and the physical damping. No derivative of the damping in the
frequency variable is needed.
-/

noncomputable section
namespace Damping.Clusters.Windows
open Set Filter MeasureTheory
open scoped Topology

variable {ι Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} (S : Windows ι U ω)
  {J : Set ℝ} {c γ : ℝ → ℝ}

def scale (w f : S.Profile) : S.Profile := fun i => w i * f i

theorem coord_scale {p : ℝ → ℝ} {w : S.Profile} (hp : ∀ i (z : ↥(S.cell i)), w i z = p z)
    (f : S.Profile) (y : Y) : S.coord (S.scale w f) y = p (ω y) * S.coord f y := by
  by_cases h : ω y ∈ ⋃ i, S.cell i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    rw [S.coord_apply hi, S.coord_apply hi, scale, mul_apply, hp, mul_assoc]
  · rw [coord, coord, stitch_of_notMem ω _ h, stitch_of_notMem ω _ h, mul_zero]

def damp (hγ : RegularDamping γ) : S.Profile := fun i =>
  ⟨fun z => γ z.val, (Spectral.continuous_damping hγ).comp_continuous continuous_subtypeVal
    (fun z => (S.positive i).trans z.property.1)⟩

theorem hi_pos (i : ι) : 0 < S.hi i :=
  zero_lt_one.trans_le ((S.positive i).trans (S.ordered i))

theorem damp_bound (hγ : RegularDamping γ) (i : ι) :
    ‖S.damp hγ i‖ ≤ (2 * (1 + γ 1)) * S.hi i ^ (2 * (1/2 : ℝ)) := by
  have h1 := hγ.2.1 1 zero_le_one
  have hi := S.hi_pos i
  rw [show (2:ℝ) * (1/2) = 1 by norm_num, Real.rpow_one]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun z => ?_
  change ‖γ z‖ ≤ _
  have hz := (S.freq_pos z).le
  rw [Real.norm_of_nonneg (hγ.2.1 _ hz)]
  obtain ⟨hm,hp,θ,hθ,hr⟩ := hγ
  have h := Dini.damping_linear_bound hm hp hθ hr _ hz
  have h2 := (S.positive i).trans (S.ordered i)
  nlinarith [z.property.2]

theorem weight_bound {q : ℝ} (hq : 0 ≤ q) (i : ι) :
    ‖S.weight q i‖ ≤ S.hi i ^ (2*q) := by
  refine (ContinuousMap.norm_le _ (Real.rpow_nonneg (S.hi_pos i).le _)).mpr fun z => ?_
  change ‖z.val ^ (2*q)‖ ≤ _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (S.freq_pos z).le _)]
  exact Real.rpow_le_rpow (S.freq_pos z).le z.property.2 (mul_nonneg zero_le_two hq)

variable {S} {x v : ℝ → S.Profile}

theorem Rapid.scale (h : S.Rapid J x) {w : S.Profile} {K q : ℝ} (hq : 0 ≤ q)
    (hK : 0 ≤ K) (hw : ∀ i, ‖w i‖ ≤ K * S.hi i ^ (2*q)) :
    S.Rapid J (fun t => S.scale w (x t)) := by
  refine ⟨fun i => continuousOn_const.mul (h.cont i),?_⟩
  intro p hp t ht
  obtain ⟨b,hb,he⟩ := h.bound (p+q) (add_nonneg hp hq) t ht
  refine ⟨fun i => K * b i, hb.mul_left K,?_⟩
  filter_upwards [he] with s hs i
  have hi := S.hi_pos i
  calc
    _ ≤ S.hi i ^ (2*p) * (K * S.hi i ^ (2*q) * ‖x s i‖) :=
      mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _))) (Real.rpow_nonneg hi.le _)
    _ = K * (S.hi i ^ (2*(p+q)) * ‖x s i‖) := by
      rw [mul_add, Real.rpow_add hi]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs i) hK

theorem Rapid.weighted (h : S.Rapid J x) {q : ℝ} (hq : 0 ≤ q) :
    S.Rapid J (fun t => S.weighted q (x t)) :=
  h.scale (w := S.weight q) hq zero_le_one (fun i => (S.weight_bound hq i).trans_eq
    (one_mul _).symm)

theorem Rapid.damped (h : S.Rapid J x) (hγ : RegularDamping γ) :
    S.Rapid J (fun t => S.scale (S.damp hγ) (x t)) := by
  have h1 := hγ.2.1 1 zero_le_one
  exact h.scale (q := 1/2) (K := 2 * (1 + γ 1)) (by norm_num)
    (by positivity) (S.damp_bound hγ)

theorem Solves.scale (h : S.Solves J γ c x v) (w : S.Profile) :
    S.Solves J γ c (fun t => S.scale w (x t)) (fun t => S.scale w (v t)) := by
  intro i z
  have he := modal_amplitude (a := 0) (f := fun t => x t i z) (v := fun t => v t i z)
    (h i z) (show EqOn c c J from fun _ _ => rfl) (w i z)
  simpa only [Windows.scale, mul_apply, mul_comm (w i z)] using he

theorem Solves.weighted (h : S.Solves J γ c x v) (q : ℝ) :
    S.Solves J γ c (fun t => S.weighted q (x t)) (fun t => S.weighted q (v t)) :=
  h.scale (S.weight q)

theorem Solves.damped (h : S.Solves J γ c x v) (hγ : RegularDamping γ) :
    S.Solves J γ c (fun t => S.scale (S.damp hγ) (x t))
      (fun t => S.scale (S.damp hγ) (v t)) :=
  h.scale (S.damp hγ)

end Damping.Clusters.Windows
