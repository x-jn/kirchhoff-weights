module

public import Damping.DichotomyGlobal
public import Damping.PowersDirichlet
public import Unified.ZeroEnergy
public import Weights.GlobalLimitSmoothDC

@[expose] public section

/-!
# Roumieu data for the damped string

The two data determine a common dilation of the associated function.
The weighted moment at radius one feeds directly into the spectral
theorem. The resulting single wave has the prescribed pointwise traces
on the closed string, and its modes are unique on common intervals.
-/

noncomputable section

open Set MeasureTheory Kirchhoff Kirchhoff.Weights Kirchhoff.Threshold.Zero

namespace Damping.Carleman

variable {M : ℕ → ℝ} {γ φ f g : ℝ → ℝ} {G : ℝ}

/-- A bounded regular damping preserves precisely the finite weights. -/
theorem converges_iff (hγ : RegularDamping γ) (hb : ∀ x ≥ 1, γ x ≤ G) (hφ : Weight φ) :
    Converges γ φ ↔ FiniteWeight φ :=
  Dichotomy.bounded_converges_iff
    ⟨hγ.1.mono (Ici_subset_Ici.mpr zero_le_one),fun x hx => hγ.2.1 x (zero_le_one.trans hx)⟩
    hb hφ

theorem smoothData (hf : Roumieu M f) : String.SmoothData (data f) := by
  have hr : RapidOn 1 (fun _ => coeff f) :=
    fun _ _ k => ⟨_,hf.moments k,fun _ _ _ => le_rfl⟩
  have hm := Dirichlet.memLp_of_continuousOn hf.continuousOn
  exact (String.smoothData_iff hm).mpr fun q _ =>
    ⟨hm,hr.summable_rpow_sq (left_mem_Ico.mpr zero_lt_one) (2*q)⟩

/-- The unique global spectral solution for every quasi-analytic
Roumieu pair, with the given multiplier at each integer frequency. -/
theorem globallySolvable (hM : DCSequence M) (hγ : RegularDamping γ) (hb : ∀ x ≥ 1, γ x ≤ G)
    (hq : QuasiAnalytic M) (hf : Roumieu M f) (hg : Roumieu M g) :
    GloballySolvable Measure.count (fun n : ℕ => (n : ℝ)) (fun n : ℕ => γ n)
      (fun s => 1+s) (data f) (data g) := by
  obtain ⟨B,hB,hE⟩ := dc_initial_energy hM hf hg
  have hw := hM.isWeight_psi_div hB
  have hφ : Weight (fun x => psi M (x/B)) := ⟨hw.2,hw.1⟩
  have hdiv := mt (converges_iff hγ hb hφ).mp ((hM.quasiAnalytic_iff_psi_div hB).mp hq)
  exact dichotomy_positive hγ hφ hdiv Powers.string_law (measurable_of_countable _) Nat.cast_nonneg
    (Powers.smooth_graph (smoothData hf) (smoothData hg)) ⟨1,zero_lt_one,(initialEnergy_iff.mp hE).2.2⟩

/-- The same smooth wave on the entire positive time ray realizes both
initial data pointwise, including the endpoints. -/
theorem global_wave (hM : DCSequence M) (hγ : RegularDamping γ) (hb : ∀ x ≥ 1, γ x ≤ G)
    (hq : QuasiAnalytic M) (hf : Roumieu M f) (hg : Roumieu M g) :
    ∃ u v : ℝ → ℕ → ℝ, String.GlobalWave γ (data f) (data g) u v ∧
      (∀ T > (0 : ℝ), String.Classical γ (String.wave u) T f g) ∧
      ∀ J : Set ℝ, J.OrdConnected → ∀ a b, String.Solves γ J (data f) (data g) a b →
        ∀ n, ∀ t ∈ J, 0 ≤ t → u t n = a t n ∧ v t n = b t n := by
  obtain ⟨u,v,hs,hu⟩ := globallySolvable hM hγ hb hq hf hg
  have hsol : String.Solves γ (Ici 0) (data f) (data g) u v := ⟨rfl,rfl,hs⟩
  obtain ⟨hm,hn,θ,hθ,hq'⟩ := hγ
  have h := hsol.global_wave (fun n => hn n (Nat.cast_nonneg _))
    (add_nonneg zero_le_one (hn 1 zero_le_one))
    (fun n => Dini.damping_linear_bound hm hn hθ hq' n (Nat.cast_nonneg _))
    (smoothData hf) (smoothData hg)
  refine ⟨u,v,h,?_,fun J hJ a b h' => Measure.ae_count_iff.mp (hu J hJ a b h'.2.2)⟩
  intro T hT
  have H := h.2.1 T hT
  refine { H with initial := ?_ }
  intro x hx
  exact ⟨(H.initial x hx).1.trans (dc_sineSeries_eqOn hf.continuousOn hf.moments hx),
    (H.initial x hx).2.trans (dc_sineSeries_eqOn hg.continuousOn hg.moments hx)⟩

theorem dirichletSolution (hM : DCSequence M) (hγ : RegularDamping γ) (hb : ∀ x ≥ 1, γ x ≤ G)
    (hq : QuasiAnalytic M) (hf : Roumieu M f) (hg : Roumieu M g) :
    Powers.DirichletSolution γ f g := by
  obtain ⟨u,v,hs,_⟩ := global_wave hM hγ hb hq hf hg
  exact ⟨u,v,hs,hs.initial_ae (Dirichlet.memLp_of_continuousOn hf.continuousOn)
    (Dirichlet.memLp_of_continuousOn hg.continuousOn)⟩

end Damping.Carleman
