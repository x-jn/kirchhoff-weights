module

public import Kirchhoff.PDE.Bootstrap
public import Kirchhoff.PDE.Spatial
public import Kirchhoff.PDE.Escape
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Removal of the constant terminal offset

The coefficient of the limiting equations is `b + S`, where `b = β - B > 0`.
Time is multiplied by `√b`. Displacement and velocity then carry different
amplitude factors. All time derivatives below include the right derivative at zero.
-/

noncomputable section

namespace Kirchhoff.Rescale

open Set Filter
open scoped Topology

variable {b T t : ℝ} {x v : ℝ → ℕ → ℝ}

/-- Frequency-weighted displacement after the change of time. -/
def X (b : ℝ) (x : ℝ → ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ := x (t / √b) n / √b

/-- Velocity after the change of time. -/
def V (b : ℝ) (v : ℝ → ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ := v (t / √b) n / b

theorem terminal_pos (hb : 0 < b) (hT : 0 < T) : 0 < √b * T :=
  mul_pos (Real.sqrt_pos_of_pos hb) hT

theorem time_mem (hb : 0 < b) (ht : t ∈ Ico 0 (√b * T)) : t / √b ∈ Ico 0 T := by
  have hr := Real.sqrt_pos_of_pos hb
  exact ⟨div_nonneg ht.1 hr.le, (div_lt_iff₀ hr).2 (by rw [mul_comm]; exact ht.2)⟩

/-- Every left-neighborhood assertion at `T` transfers to the new terminal time. -/
theorem time_tendsto (hb : 0 < b) (T : ℝ) :
    Tendsto (fun t : ℝ => t / √b) (𝓝[<] (√b * T)) (𝓝[<] T) := by
  have hr := Real.sqrt_pos_of_pos hb
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto id (𝓝[<] (√b * T)) (𝓝 (√b * T)) :=
      tendsto_id'.mpr nhdsWithin_le_nhds
    simpa only [id_eq, mul_div_cancel_left₀ _ hr.ne'] using h.div_const (√b)
  · refine eventually_mem_nhdsWithin.mono fun t ht => ?_
    exact (div_lt_iff₀ hr).mpr (by rw [mul_comm]; exact ht)

theorem rapid (hb : 0 < b) (h : RapidOn T x) (a : ℝ) :
    RapidOn (√b * T) (fun t n => x (t / √b) n / a) := by
  intro τ hτ k
  obtain ⟨M, hM, hbound⟩ := h _ (time_mem hb hτ) k
  refine ⟨(fun n => M n / |a|), hM.div_const _, ?_⟩
  intro t ht n
  have htime : t / √b ∈ Icc 0 (τ / √b) :=
    ⟨div_nonneg ht.1 (Real.sqrt_nonneg _),
     div_le_div_of_nonneg_right ht.2 (Real.sqrt_nonneg _)⟩
  rw [abs_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hbound _ htime n) (abs_nonneg _)

/-- Summation of the scaled squares with an explicit witness for the series. -/
theorem scaled_squares (a : ℝ) {u : ℕ → ℝ} (hu : Summable (fun n => u n ^ 2)) :
    HasSum (fun n => (u n / a) ^ 2) ((∑' n, u n ^ 2) / a ^ 2) := by
  simpa only [div_pow] using hu.hasSum.div_const (a ^ 2)

theorem strain_X (hb : 0 < b) (h : RapidOn T x) (ht : t ∈ Ico 0 (√b * T)) :
    modalStrain (X b x) t = modalStrain x (t / √b) / b := by
  have hs := (scaled_squares (√b) (h.square.summable (time_mem hb ht))).tsum_eq
  rw [Real.sq_sqrt hb.le] at hs
  exact hs

theorem strain_V (hb : 0 < b) (h : RapidOn T v) (ht : t ∈ Ico 0 (√b * T)) :
    modalStrain (V b v) t = modalStrain v (t / √b) / b ^ 2 :=
  (scaled_squares b (h.square.summable (time_mem hb ht))).tsum_eq

theorem coefficient (hb : 0 < b) (h : RapidOn T x) (ht : t ∈ Ico 0 (√b * T)) :
    1 + modalStrain (X b x) t = (b + modalStrain x (t / √b)) / b := by
  rw [strain_X hb h ht, add_div, div_self hb.ne']

theorem deriv_scale {f : ℝ → ℝ} {z : ℝ} (hb : 0 < b)
    (hf : HasDerivWithinAt f z (Ici 0) (t / √b)) (a : ℝ) :
    HasDerivWithinAt (fun s => f (s / √b) / a) (z * (1 / √b) / a) (Ici 0) t := by
  have htime := ((hasDerivAt_id' t).div_const (√b)).hasDerivWithinAt (s := Ici 0)
  have hmaps : MapsTo (fun r : ℝ => r / √b) (Ici 0) (Ici 0) :=
    fun _ hr => div_nonneg hr (Real.sqrt_pos_of_pos hb).le
  exact (hf.comp (h := fun r : ℝ => r / √b) t htime hmaps).div_const a

/-- Exact transformation from the shifted equations to the classical law `1 + S`. -/
theorem normalize (hb : 0 < b) (h : ModalSolution b T x v) :
    ModalSolution 1 (√b * T) (X b x) (V b v) := by
  refine ⟨rapid hb h.rapidX _, rapid hb h.rapidV _, ?_, ?_⟩
  · intro t ht n
    apply (deriv_scale hb (h.dx _ (time_mem hb ht) n) (√b)).congr_deriv
    rw [mul_one_div, div_div, Real.mul_self_sqrt hb.le, mul_div_assoc]
    rfl
  · intro t ht n
    apply (deriv_scale hb (h.dv _ (time_mem hb ht) n) b).congr_deriv
    rw [coefficient hb h.rapidX ht, X]
    ring

/-- The doubled energy of the normalized system scales by `b⁻²`. -/
theorem energy (hb : 0 < b) (h : ModalSolution b T x v) (ht : t ∈ Ico 0 (√b * T)) :
    modalEnergy 1 (X b x) (V b v) t = modalEnergy b x v (t / √b) / b ^ 2 := by
  rw [modalEnergy, modalEnergy, strain_X hb h.rapidX ht, strain_V hb h.rapidV ht]
  field_simp

/-- Expanding the shifted potential makes its constant contribution explicit. -/
theorem potential (β B S : ℝ) :
    β * (S - B) + (S - B) ^ 2 / 2 = (β - B) * S + S ^ 2 / 2 - β * B + B ^ 2 / 2 := by
  ring

/-- The same offsets `B` and `G` apply throughout the trajectory. -/
theorem offset_energy {β B G E : ℝ} (hb : 0 < β - B) (h : ModalSolution (β - B) T x v)
    (hoff : ∀ s ∈ Ico 0 T,
      modalStrain v s + β * (modalStrain x s - B) + (modalStrain x s - B) ^ 2 / 2 = E + G)
    (ht : t ∈ Ico 0 (√(β - B) * T)) :
    modalEnergy 1 (X (β - B) x) (V (β - B) v) t =
      (E + G + β * B - B ^ 2 / 2) / (β - B) ^ 2 := by
  rw [energy hb h ht]
  congr 1
  rw [modalEnergy, ← hoff _ (time_mem hb ht)]
  ring

/-- The same positive lower bound up to a fixed factor holds on moving finite sets
of arbitrarily high frequencies, with no choice of a subsequence of times. -/
theorem escapes {c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (he : Escape.Escapes (𝓝[<] T) x v c) :
    ∃ d > 0, Escape.Escapes (𝓝[<] (√b * T)) (X b x) (V b v) d := by
  refine ⟨min ((√b)⁻¹ ^ 2) (b⁻¹ ^ 2) * c, by positivity, ?_⟩
  have he' := (he.reparam (time_tendsto hb T)).rescale (a := (√b)⁻¹) (b := b⁻¹)
  unfold X V
  simpa only [div_eq_inv_mul] using he'

/-- The modewise rescaling is exactly the stated rescaling of the physical field. -/
theorem reconstruct_X (hb : 0 < b) (h : RapidOn T x) (ht : t ∈ Ico 0 (√b * T)) (y : ℝ) :
    reconstruct (X b x) t y = reconstruct x (t / √b) y / √b := by
  have hs := summable_sineSeries (summable_div_freq (h.summable (time_mem hb ht))) y
  simp only [reconstruct, displacement, sineSeries, X]
  refine ((hs.hasSum.div_const (√b)).congr_fun ?_).tsum_eq
  intro n
  ring

/-- Equivalent real-power normalization, with the exponent interpreted over ℝ. -/
theorem reconstruct_rpow (hb : 0 < b) (h : RapidOn T x) (ht : t ∈ Ico 0 (√b * T)) (y : ℝ) :
    reconstruct (X b x) t y = b ^ (-(1/2 : ℝ)) * reconstruct x (t / √b) y := by
  rw [reconstruct_X hb h ht, Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow, div_eq_inv_mul]

/-- The reconstructed velocity series has the extra inverse factor of `√b`. -/
theorem sineSeries_V (hb : 0 < b) (h : RapidOn T v) (ht : t ∈ Ico 0 (√b * T)) (y : ℝ) :
    sineSeries (V b v t) y = sineSeries (v (t / √b)) y / b := by
  have hs := summable_sineSeries (h.summable (time_mem hb ht)) y
  refine ((hs.hasSum.div_const b).congr_fun ?_).tsum_eq
  intro n
  rw [V]
  ring

/-- Single-coordinate left limits transform with the same constants as the trajectory. -/
theorem limits {p q : ℕ → ℝ} (hb : 0 < b)
    (hx : ∀ n, Tendsto (fun t => x t n) (𝓝[<] T) (𝓝 (p n)))
    (hv : ∀ n, Tendsto (fun t => v t n) (𝓝[<] T) (𝓝 (q n))) (n : ℕ) :
    Tendsto (fun t => X b x t n) (𝓝[<] (√b * T)) (𝓝 (p n / √b)) ∧
      Tendsto (fun t => V b v t n) (𝓝[<] (√b * T)) (𝓝 (q n / b)) :=
  ⟨((hx n).comp (time_tendsto hb T)).div_const _,
   ((hv n).comp (time_tendsto hb T)).div_const _⟩

/-- Both limiting squared norms are expressed by convergent series. -/
theorem terminal_sums {p q : ℕ → ℝ} {B G : ℝ} (hb : 0 < b)
    (hB : HasSum (fun n => p n ^ 2) B) (hG : HasSum (fun n => q n ^ 2) G) :
    HasSum (fun n => (p n / √b) ^ 2) (B / b) ∧
      HasSum (fun n => (q n / b) ^ 2) (G / b ^ 2) := by
  constructor
  · have hx := scaled_squares (√b) hB.summable
    rw [Real.sq_sqrt hb.le, hB.tsum_eq] at hx
    exact hx
  · have hv := scaled_squares b hG.summable
    rw [hG.tsum_eq] at hv
    exact hv

/-- Doubled energy of a single pair of normalized modal sequences. -/
def traceEnergy (p q : ℕ → ℝ) : ℝ :=
  (∑' n, q n ^ 2) + (∑' n, p n ^ 2) + (∑' n, p n ^ 2) ^ 2 / 2

theorem trace_energy {p q : ℕ → ℝ} {β B G : ℝ} (hb : 0 < β - B)
    (hB : HasSum (fun n => p n ^ 2) B) (hG : HasSum (fun n => q n ^ 2) G) :
    traceEnergy (fun n => p n / √(β - B)) (fun n => q n / (β - B)) =
      (G + β * B - B ^ 2 / 2) / (β - B) ^ 2 := by
  obtain ⟨hp, hq⟩ := terminal_sums hb hB hG
  rw [traceEnergy, hp.tsum_eq, hq.tsum_eq]
  field_simp
  ring

/-- The terminal energy loss is positive at fixed offsets, independently of
the rate at which the active frequencies diverge. -/
theorem energy_gap {p q : ℕ → ℝ} {β B G E : ℝ} (hb : 0 < β - B) (hE : 0 < E)
    (h : ModalSolution (β - B) T x v)
    (hoff : ∀ s ∈ Ico 0 T,
      modalStrain v s + β * (modalStrain x s - B) + (modalStrain x s - B) ^ 2 / 2 = E + G)
    (hB : HasSum (fun n => p n ^ 2) B) (hG : HasSum (fun n => q n ^ 2) G)
    (ht : t ∈ Ico 0 (√(β - B) * T)) :
    modalEnergy 1 (X (β - B) x) (V (β - B) v) t -
      traceEnergy (fun n => p n / √(β - B)) (fun n => q n / (β - B)) =
      E / (β - B) ^ 2 ∧ 0 < E / (β - B) ^ 2 := by
  rw [offset_energy hb h hoff ht, trace_energy hb hB hG]
  exact ⟨by ring, by positivity⟩

end Kirchhoff.Rescale
