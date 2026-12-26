module

public import Kirchhoff.Statement
public import Weights.PhaseSpectralPoint
public import Damping.DirectSumRoot

@[expose] public section

/-!
# A diagonal test for the discrete operator implication

The maximal square multiplier on real sequences has the prescribed
eigenfrequencies, even with repetitions or accumulation points.
Taking the frequencies n+1 gives the normalized Dirichlet example.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic.Diagonal

open Damping.Spectral MeasureTheory Set

abbrev Space := Lp ℝ 2 (Measure.count : Measure ℕ)

def model : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.refl ℝ Space

def operator (w : ℕ → ℝ) : Space →ₗ.[ℝ] Space :=
  Damping.Spectral.root model (fun n => w n ^ 2)

theorem represents {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) :
    Damping.Spectral.Represents (operator w) model w :=
  ⟨measurable_of_countable _,hw,fun x z => root_graph_iff model _ x z⟩

theorem eigen {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) :
    eigenfrequencies (operator w) = range w := by
  ext x
  have hr := represents hw
  constructor
  · rintro ⟨hx,v,hv,h⟩
    have hne : ∃ n : ℕ, model v n ≠ 0 := by
      by_contra! hzero
      apply hv
      apply model.injective
      rw [map_zero]
      apply Lp.ext
      filter_upwards [Lp.coeFn_zero ℝ 2 (Measure.count : Measure ℕ)] with n hn
      exact (hzero n).trans hn.symm
    obtain ⟨n,hn⟩ := hne
    have hmul := (hr.2.2 _ _).mp h
    rw [map_smul] at hmul
    have he := (Measure.ae_count_iff.mp hmul) n
    rw [Measure.ae_count_iff.mp (Lp.coeFn_smul (x^2) (model v)) n,
      Pi.smul_apply,smul_eq_mul,smul_eq_mul] at he
    exact ⟨n,((sq_eq_sq₀ hx (hw n)).mp (mul_right_cancel₀ hn he)).symm⟩
  rintro ⟨n,rfl⟩
  have hm : (Measure.count : Measure ℕ) {n} ≠ ⊤ := by simp
  let v := indicatorConstLp 2 (measurableSet_singleton n) hm (1 : ℝ)
  have hv : ∀ m, model v m = ({n} : Set ℕ).indicator (fun _ => (1:ℝ)) m :=
    Measure.ae_count_iff.mp (show (v : ℕ → ℝ) =ᵐ[Measure.count]
      ({n} : Set ℕ).indicator (fun _ => (1:ℝ)) from indicatorConstLp_coeFn)
  refine ⟨hw n,v,?_,(hr.2.2 _ _).mpr ?_⟩
  · intro hz
    have he := hv n
    rw [hz,map_zero,Measure.ae_count_iff.mp (Lp.coeFn_zero ℝ 2 (Measure.count : Measure ℕ)) n]
      at he
    simp at he
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul (w n ^ 2) (model v)] with m he
  rw [he,Pi.smul_apply,hv]
  by_cases hm' : m = n
  · rw [hm']
  simp [hm']

theorem dirichlet_nonnegative (n : ℕ) : 0 ≤ Kirchhoff.freq n := by unfold freq; positivity

theorem dirichlet : RelativelyDense (eigenfrequencies (operator Kirchhoff.freq)) := by
  rw [eigen dirichlet_nonnegative]
  refine ⟨1/2,by norm_num,1,one_pos,?_⟩
  intro x hx
  refine ⟨Kirchhoff.freq ⌊x-1/2⌋₊,mem_range_self _,?_⟩
  unfold freq
  rw [abs_le]
  constructor <;> linarith [Nat.floor_le (show 0 ≤ x-1/2 by linarith),Nat.lt_floor_add_one (x-1/2)]

end Kirchhoff.Weights.Phase.Atomic.Diagonal
