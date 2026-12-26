module

public import Weights.GlobalLimitStrong
public import Weights.DCFourierParts
public import Kirchhoff.PDE.Reconstruction
public import Kirchhoff.PDE.Consequences

@[expose] public section

/-!
# Recovery of global smooth strings and the obstruction from a singular trace

When the data have all polynomial moments, the local bound on modal
energies places the *same* pair of trajectories in the rapid class on
every compact time interval. A putative global strong solution with
smooth compatible data would thus give a smooth continuation, even if
its velocity had initially been specified only as an L² representative.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter MeasureTheory SpatialGevrey StrongEvolution
open scoped Topology

variable {a b : ℕ → ℝ} {x v : ℝ → ℕ → ℝ} {φ f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T : ℝ}

theorem moments_of_domains (hf : ∀ q : ℝ, 0 ≤ q → InDomain q f) : Moments (coeff f) := by
  intro k
  have hs := (hf (((k:ℝ)+1) / 2) (by positivity)).2
  have he : 2 * (((k:ℝ)+1) / 2) = ((k+1 : ℕ) : ℝ) := by push_cast; ring
  simp only [mode,he,Real.rpow_natCast] at hs
  apply (displacement_summable hs).abs.congr
  intro n
  rw [abs_div,abs_mul,abs_of_pos (freq_pos n),abs_of_nonneg (pow_nonneg (freq_pos n).le _),
    pow_succ,div_eq_iff (freq_ne_zero n)]
  ring

theorem GlobalModes.modalSolution (h : GlobalModes a b x v) (ha : Moments a)
    (hb : Moments b) (T : ℝ) : ModalSolution 1 T x v := by
  have rapid (z : ℝ → ℕ → ℝ) (hz : ∀ t n, z t n ^ 2 ≤ x t n ^ 2 + v t n ^ 2) :
      RapidOn T z := by
    intro τ hτ k
    obtain ⟨L,hL,hl⟩ := h.bound (τ+1) (by linarith [hτ.1])
    refine ⟨_,((ha k).add (hb k)).mul_left (Real.sqrt L),?_⟩
    intro t ht n
    have hs := (hz t n).trans (hl t ⟨ht.1,ht.2.trans (lt_add_one τ).le⟩ n)
    have hsq : a n ^ 2 + b n ^ 2 ≤ (|a n| + |b n|) ^ 2 := by
      linarith only [sq_abs (a n),sq_abs (b n),mul_nonneg (abs_nonneg (a n)) (abs_nonneg (b n))]
    have he : |z t n| ≤ Real.sqrt L * (|a n| + |b n|) := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs,mul_pow,Real.sq_sqrt hL.le]
      exact hs.trans (mul_le_mul_of_nonneg_left hsq hL.le)
    rw [← mul_add,mul_left_comm (Real.sqrt L)]
    exact mul_le_mul_of_nonneg_left he (pow_nonneg (freq_pos n).le k)
  exact ⟨rapid x (fun _ _ => le_add_of_nonneg_right (sq_nonneg _)),
    rapid v (fun _ _ => le_add_of_nonneg_left (sq_nonneg _)),
    fun t ht => h.dx t ht.1, fun t ht => h.dv t ht.1⟩

/-- One trajectory on the entire half-line, smooth including its initial
time and the spatial endpoints. -/
theorem GlobalString.smooth (h : GlobalString f g)
    (cf : ContinuousOn f (Icc 0 Real.pi)) (cg : ContinuousOn g (Icc 0 Real.pi))
    (mf : Moments (coeff f)) (mg : Moments (coeff g)) :
    ∃ w : ℝ → ℝ → ℝ, (∀ S : ℝ, 0 < S → SmoothSolution w S f g) ∧
      (∀ t ≥ 0, ∀ q : ℝ, InDomain q (w t) ∧ InDomain q (velocity w t)) ∧
      ∀ t ≥ 0, doubledEnergy w t = doubledEnergy w 0 := by
  obtain ⟨u,v,hu,hv,he,hs⟩ := h
  have hx : posModes u 0 = fun n => freq n * coeff f n := by
    funext n
    rw [posModes,coeff_eq_ae hu]
  have hz : velModes v 0 = coeff g := coeff_eq_ae hv
  have hm := hs.toGlobalModes he
  rw [hx,hz] at hm
  have hp := hm.modalSolution mf.shift mg
  have hi : reconstruct (posModes u) 0 = sineSeries (coeff f) := by
    change sineSeries (fun n => posModes u 0 n / freq n) = _
    rw [hx]
    exact congrArg sineSeries (funext fun n => mul_div_cancel_left₀ _ (freq_ne_zero n))
  refine ⟨reconstruct (posModes u),?_,?_,?_⟩
  · intro S hS
    have hsol := (hp S).smoothSolution hS
    refine { hsol with initial := ?_ }
    intro y hy
    have h₁ := (hsol.initial y hy).2
    rw [hz] at h₁
    exact ⟨(congrFun hi y).trans (dc_sineSeries_eqOn cf mf hy),
      h₁.trans (dc_sineSeries_eqOn cg mg hy)⟩
  · exact fun t ht => (hp (t+1)).inDomain ⟨ht,lt_add_one t⟩
  · exact fun t ht => (hp (t+1)).doubledEnergy_eq_initial ⟨ht,lt_add_one t⟩

/-- The obstruction concerns global *strong* solutions as well as smooth
ones. The only higher domain hypotheses are at time zero. -/
theorem no_global_of_noStrongTrace (hT : 0 < T) (hu : SmoothSolution u T f g)
    (hdom : ∀ q : ℝ, 0 ≤ q → InDomain q (u 0) ∧ InDomain q (velocity u 0))
    (htr : NoStrongTrace u T) : ¬ GlobalString f g := by
  intro h
  have ht : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have h₀ : EqOn (u 0) f (Icc 0 Real.pi) := fun x hx => (hu.initial x hx).1
  have h₁ : EqOn (velocity u 0) g (Icc 0 Real.pi) := fun x hx => (hu.initial x hx).2
  have cf := (hu.spatial_C2 ht).continuousOn.congr h₀.symm
  have cg := (continuousOn_spaceSlice hu.continuousOn_velocity ht).congr h₁.symm
  have ce {F G : ℝ → ℝ} (he : EqOn F G (Icc 0 Real.pi)) : coeff F = coeff G := by
    apply coeff_eq_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact he (Ioo_subset_Icc_self hx)
  have mf := moments_of_domains (f := u 0) fun q hq => (hdom q hq).1
  have mg := moments_of_domains (f := velocity u 0) fun q hq => (hdom q hq).2
  rw [ce h₀] at mf
  rw [ce h₁] at mg
  obtain ⟨w,hw,_⟩ := h.smooth cf cg mf mg
  exact (lt_add_one T).not_ge (hu.maximal hT htr (hw (T+1) (by linarith)))

/-- The all-weights condition contains the divergent-case initial
energy at every positive scale. -/
theorem AllData.initialEnergy (hd : AllData φ f g)
    (hf : MemLp f 2 stringMeasure) (hg : MemLp g 2 stringMeasure) {r : ℝ} (hr : 0 < r) :
    InitialEnergy φ r f g := by
  refine ⟨hf,hg,Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hd r 3 hr (by norm_num))⟩
  · have := freq_pos n
    positivity
  have hn : 1 ≤ freq n := by simp [freq]
  have hs := le_mul_of_one_le_left (sq_nonneg (coeff g n)) (one_le_pow₀ hn (n := 2))
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  calc
    _ ≤ Real.exp (r * φ (freq n)) * freq n *
        (freq n ^ 2 * coeff f n ^ 2 + freq n ^ 2 * coeff g n ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) (mul_nonneg (Real.exp_pos _).le (freq_pos n).le)
    _ = _ := by ring

/-- A singular witness contradicts global existence for its very own
initial data. This implication needs no converse construction. -/
theorem Breakdown.obstruction (h : Breakdown φ) :
    ∃ f g, (∀ r : ℝ, 0 < r → InitialEnergy φ r f g) ∧ ¬ GlobalString f g := by
  obtain ⟨T,f,g,u,hT,hd,hu,hm,_,htr,_⟩ := h
  have ht : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  refine ⟨f,g,?_,no_global_of_noStrongTrace hT hu (hm 0 ht) htr⟩
  have cf : ContinuousOn f (Icc 0 Real.pi) :=
    (hu.spatial_C2 ht).continuousOn.congr fun x hx => (hu.initial x hx).1.symm
  have cg : ContinuousOn g (Icc 0 Real.pi) :=
    (continuousOn_spaceSlice hu.continuousOn_velocity ht).congr fun x hx => (hu.initial x hx).2.symm
  exact fun _ => hd.initialEnergy (Dirichlet.memLp_of_continuousOn cf)
    (Dirichlet.memLp_of_continuousOn cg)

/-- Necessity of integrability for breakdown, proved without assuming the
finite-integral direction. -/
theorem Breakdown.finite (h : Breakdown φ) (hφ : IsWeight φ) : FiniteWeight φ := by
  obtain ⟨f,g,hd,hn⟩ := h.obstruction
  by_contra hdiv
  exact hn (global_of_divergent hφ hdiv ⟨1,zero_lt_one,hd _ zero_lt_one⟩)

/-- If the finite direction is supplied, the threshold is an equivalence
for global strong solvability with the stated initial energy. -/
theorem global_iff_divergent_of_finiteDirection (hb : FiniteDirection) (hφ : IsWeight φ) :
    (∀ f g, (∃ r : ℝ, 0 < r ∧ InitialEnergy φ r f g) → GlobalString f g) ↔ ¬ FiniteWeight φ := by
  refine ⟨fun hg hfin => ?_,fun h _ _ => global_of_divergent hφ h⟩
  obtain ⟨f,g,hd,hn⟩ := (hb φ hφ hfin).obstruction
  exact hn (hg f g ⟨1,zero_lt_one,hd _ zero_lt_one⟩)

end Kirchhoff.Weights

