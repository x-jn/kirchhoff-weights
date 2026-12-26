module

public import Kirchhoff.PDE.Series
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

/-!
# Passage to the modal limit

The finite systems are extended by zero in unused frequencies. Bounds are
required only eventually on each closed time interval below the limiting
end time. The same index of approximation is used for both components,
all frequencies and the offset in the equation.

Dominated convergence for series is applied in the supremum norm on each
compact interval. The limiting integral equations then follow by uniform
convergence. The initial time is included when differentiating them.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Kirchhoff.Analysis.Limit

/-- Compact uniform convergence of each individual mode. -/
def Converges (T : ℝ) (X : ℕ → ℝ → ℕ → ℝ) (x : ℝ → ℕ → ℝ) : Prop :=
  ∀ τ ∈ Ico 0 T, ∀ n,
    TendstoUniformlyOn (fun N t => X N t n) (fun t => x t n) atTop (Icc 0 τ)

/-- Eventual uniform majorants of polynomial moments of the approximants. -/
def Majorant (T : ℝ) (X : ℕ → ℝ → ℕ → ℝ) : Prop :=
  ∀ τ ∈ Ico 0 T, ∀ k : ℕ, ∃ M : ℕ → ℝ, Summable M ∧
    ∀ᶠ N in atTop, ∀ t ∈ Icc 0 τ, ∀ n, freq n ^ k * |X N t n| ≤ M n

variable {T τ t : ℝ} {X V : ℕ → ℝ → ℕ → ℝ} {x v : ℝ → ℕ → ℝ}

theorem Converges.coord (hx : Converges T X x) (ht : t ∈ Ico 0 T) (n : ℕ) :
    Tendsto (fun N => X N t n) atTop (𝓝 (x t n)) :=
  (hx t ht n).tendsto_at ⟨ht.1, le_rfl⟩

theorem Converges.rapidOn (hx : Converges T X x) (hX : Majorant T X) : RapidOn T x := by
  intro τ hτ k
  obtain ⟨M, hM, hm⟩ := hX τ hτ k
  refine ⟨M, hM, ?_⟩
  intro t ht n
  exact le_of_tendsto (((hx τ hτ n).tendsto_at ht).abs.const_mul (freq n ^ k))
    (hm.mono fun N hN => hN t ht n)

theorem summable_sq {M : ℕ → ℝ} (hM : Summable M) :
    Summable (fun n => (M n) ^ 2) := by
  apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ (hM.norm.mul_left (∑' n, ‖M n‖))
  intro n
  have h := hM.norm.le_tsum n (fun j _ => norm_nonneg _)
  simpa only [Real.norm_eq_abs, ← sq, sq_abs] using
    mul_le_mul_of_nonneg_right h (norm_nonneg (M n))

theorem Majorant.squared (hX : Majorant T X) (hτ : τ ∈ Ico 0 T) :
    ∃ M : ℕ → ℝ, Summable M ∧
      ∀ᶠ N in atTop, ∀ t ∈ Icc 0 τ, ∀ n, ‖X N t n ^ 2‖ ≤ M n := by
  obtain ⟨M, hM, hm⟩ := hX τ hτ 0
  refine ⟨_, summable_sq hM, ?_⟩
  filter_upwards [hm] with N hN t ht n
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using hN t ht n) _

theorem strain_tendsto (hx : Converges T X x) (hX : Majorant T X) (ht : t ∈ Ico 0 T) :
    Tendsto (fun N => modalStrain (X N) t) atTop (𝓝 (modalStrain x t)) := by
  obtain ⟨M, hM, hm⟩ := hX.squared ht
  exact tendsto_tsum_of_dominated_convergence
    (f := fun N n => X N t n ^ 2) (g := fun n => x t n ^ 2)
    hM (fun n => (hx.coord ht n).pow 2)
    (hm.mono fun N hN => hN t ⟨ht.1, le_rfl⟩)

section Uniform

/-- Real functions on a closed time interval with their supremum norm. -/
private abbrev Path (τ : ℝ) := C(Icc (0 : ℝ) τ, ℝ)

/-- Realize uniform convergence by convergence in the complete space of continuous
functions. Only a tail of the approximants needs to coincide with these representatives. -/
private def OnInterval (τ : ℝ) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ P : ℕ → Path τ, ∃ p : Path τ, Tendsto P atTop (𝓝 p) ∧
    (∀ᶠ N in atTop, ∀ t : Icc (0 : ℝ) τ, P N t = F N t) ∧
    ∀ t : Icc (0 : ℝ) τ, p t = f t

variable {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}

private theorem OnInterval.of_continuous
    (h : TendstoUniformlyOn F f atTop (Icc 0 τ))
    (hc : ∀ N, Continuous (F N)) : OnInterval τ F f := by
  have hcont := h.continuousOn (Eventually.frequently
    (Eventually.of_forall fun N => (hc N).continuousOn))
  refine ⟨fun N => ⟨_, ((hc N).continuousOn (s := Icc 0 τ)).domRestrict⟩,
    ⟨_, hcont.domRestrict⟩, ?_, Eventually.of_forall (fun _ _ => rfl), fun _ => rfl⟩
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp h)

private theorem OnInterval.uniform (h : OnInterval τ F f) :
    TendstoUniformlyOn F f atTop (Icc 0 τ) := by
  obtain ⟨P, p, hp, hP, he⟩ := h
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have hlim := ContinuousMap.tendsto_iff_tendstoUniformly.mp hp
  have eq : (⇑p) = f ∘ Subtype.val := funext he
  rw [← eq]
  intro u hu
  filter_upwards [hlim u hu, hP] with N hN hP' t
  rw [← hP' t]
  exact hN t

private theorem OnInterval.continuous (h : OnInterval τ F f) :
    ∀ᶠ N in atTop, ContinuousOn (F N) (Icc 0 τ) := by
  obtain ⟨P, p, _, hP, _⟩ := h
  filter_upwards [hP] with N hN
  rw [continuousOn_iff_continuous_domRestrict, show (Icc 0 τ).domRestrict (F N) = ⇑(P N)
    from (funext hN).symm]
  exact (P N).continuous

private theorem OnInterval.const {b : ℕ → ℝ} {b' : ℝ} (hb : Tendsto b atTop (𝓝 b')) :
    OnInterval τ (fun N _ => b N) (fun _ => b') :=
  OnInterval.of_continuous (hb.tendstoUniformlyOn_const _) (fun _ => continuous_const)

private theorem OnInterval.mul (h : OnInterval τ F f) (k : OnInterval τ G g) :
    OnInterval τ (fun N t => F N t * G N t) (fun t => f t * g t) := by
  obtain ⟨P, p, hp, hP, he⟩ := h
  obtain ⟨Q, q, hq, hQ, hd⟩ := k
  refine ⟨_, _, hp.mul hq, ?_, fun t => congrArg₂ (· * ·) (he t) (hd t)⟩
  filter_upwards [hP, hQ] with N hN kN t
  exact congrArg₂ (· * ·) (hN t) (kN t)

private theorem OnInterval.add (h : OnInterval τ F f) (k : OnInterval τ G g) :
    OnInterval τ (fun N t => F N t + G N t) (fun t => f t + g t) := by
  obtain ⟨P, p, hp, hP, he⟩ := h
  obtain ⟨Q, q, hq, hQ, hd⟩ := k
  refine ⟨_, _, hp.add hq, ?_, fun t => congrArg₂ (· + ·) (he t) (hd t)⟩
  filter_upwards [hP, hQ] with N hN kN t
  exact congrArg₂ (· + ·) (hN t) (kN t)

private theorem strain_path (hx : Converges T X x) (hX : Majorant T X)
    (hc : ∀ N n, Continuous (fun t => X N t n)) (hτ : τ ∈ Ico 0 T) :
    OnInterval τ (fun N => modalStrain (X N)) (modalStrain x) := by
  have cx (n : ℕ) : ContinuousOn (fun t => x t n) (Icc 0 τ) :=
    (hx τ hτ n).continuousOn (Eventually.of_forall (fun N => (hc N n).continuousOn)).frequently
  let P (N n : ℕ) : Path τ := ⟨_, ((hc N n).continuousOn (s := Icc 0 τ)).domRestrict⟩
  let p (n : ℕ) : Path τ := ⟨_, (cx n).domRestrict⟩
  have hp (n : ℕ) : Tendsto (fun N => P N n) atTop (𝓝 (p n)) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr
      (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp (hx τ hτ n))
  obtain ⟨M, hM, hm⟩ := hX.squared hτ
  have hP : ∀ᶠ N in atTop, ∀ n, ‖P N n ^ 2‖ ≤ M n := by
    filter_upwards [hm] with N hN n
    have h0 := (norm_nonneg _).trans (hN 0 ⟨le_rfl, hτ.1⟩ n)
    exact (ContinuousMap.norm_le _ h0).mpr (fun t => hN t t.2 n)
  have hsum : Summable (fun n => p n ^ 2) :=
    .of_norm_bounded hM fun n => le_of_tendsto ((hp n).pow 2).norm
      (hP.mono fun N hN => hN n)
  refine ⟨fun N => ∑' n, P N n ^ 2, ∑' n, p n ^ 2,
    tendsto_tsum_of_dominated_convergence (f := fun N n => P N n ^ 2)
      (g := fun n => p n ^ 2) hM (fun n => (hp n).pow 2) hP, ?_, ?_⟩
  · filter_upwards [hP] with N hN t
    have hS : Summable (fun n => P N n ^ 2) := .of_norm_bounded hM hN
    exact tsum_apply hS t
  · intro t
    exact tsum_apply hsum t

/-- The full stiffness term converges uniformly on each compact time interval. -/
theorem strain_uniform (hx : Converges T X x) (hX : Majorant T X)
    (hc : ∀ N n, Continuous (fun t => X N t n)) (hτ : τ ∈ Ico 0 T) :
    TendstoUniformlyOn (fun N => modalStrain (X N)) (modalStrain x) atTop (Icc 0 τ) :=
  (strain_path hx hX hc hτ).uniform

private theorem OnInterval.comp {m : ℝ → ℝ} (h : OnInterval τ F f) (hm : Continuous m) :
    OnInterval τ (fun N t => m (F N t)) (fun t => m (f t)) := by
  obtain ⟨P, p, hp, hP, he⟩ := h
  let M : C(ℝ, ℝ) := ⟨m, hm⟩
  refine ⟨fun N => M.comp (P N), M.comp p, (M.continuous_postcomp.tendsto p).comp hp, ?_,
    fun t => congrArg m (he t)⟩
  filter_upwards [hP] with N hN t
  exact congrArg m (hN t)

private theorem law_path {m : ℝ → ℝ} (hm : ∀ s : ℝ, 0 ≤ s → ContinuousAt m s)
    (hX : Majorant T X) (hx : Converges T X x)
    (hxc : ∀ N n, Continuous (fun s => X N s n)) (τ : ℝ) (hτ : τ ∈ Ico 0 T) :
    OnInterval τ (fun N t => m (modalStrain (X N) t)) (fun t => m (modalStrain x t)) := by
  have hc : Continuous (fun s => m (max s 0)) :=
    continuous_iff_continuousAt.mpr fun s =>
      (hm _ (le_max_right s 0)).comp (f := fun r : ℝ => max r 0) (continuousAt_id.max continuousAt_const)
  have hn (y : ℝ → ℕ → ℝ) (t : ℝ) : 0 ≤ modalStrain y t :=
    tsum_nonneg fun i => sq_nonneg _
  simpa only [max_eq_left (hn _ _)] using (strain_path hx hX hxc hτ).comp hc

/-- Uniform convergence after evaluating a law continuous at all nonnegative strains. -/
theorem law_tendsto {m : ℝ → ℝ} (hm : ∀ s : ℝ, 0 ≤ s → ContinuousAt m s)
    (hX : Majorant T X) (hx : Converges T X x)
    (hxc : ∀ N n, Continuous (fun s => X N s n)) (τ : ℝ) (hτ : τ ∈ Ico 0 T) :
    TendstoUniformlyOn (fun N t => m (modalStrain (X N) t))
      (fun t => m (modalStrain x t)) atTop (Icc 0 τ) :=
  (law_path hm hX hx hxc τ hτ).uniform

/-- The nonlinear right-hand side has the same mode of convergence. -/
theorem composition_tendsto {m : ℝ → ℝ} (hm : ∀ s : ℝ, 0 ≤ s → ContinuousAt m s)
    (hX : Majorant T X) (hx : Converges T X x) (hxc : ∀ N n, Continuous (fun s => X N s n)) :
    Converges T (fun N t n => -freq n * m (modalStrain (X N) t) * X N t n)
      (fun t n => -freq n * m (modalStrain x t) * x t n) ∧
    ∀ τ ∈ Ico 0 T, ∀ n, ∀ᶠ N in atTop,
      ContinuousOn (fun t => -freq n * m (modalStrain (X N) t) * X N t n) (Icc 0 τ) := by
  have h (τ : ℝ) (hτ : τ ∈ Ico 0 T) (n : ℕ) :=
    ((OnInterval.const (tendsto_const_nhds (x := -freq n))).mul
      (law_path hm hX hx hxc τ hτ)).mul
      (OnInterval.of_continuous (hx τ hτ n) (fun N => hxc N n))
  exact ⟨fun τ hτ n => (h τ hτ n).uniform, fun τ hτ n => (h τ hτ n).continuous⟩

end Uniform

section Equations

variable {F : ℕ → ℝ → ℕ → ℝ} {f : ℝ → ℕ → ℝ}

/-- The interval-integral form of each mode equation, including the initial value. -/
theorem integral_equation
    (h : ∀ N t n, HasDerivAt (fun s => X N s n) (F N t n) t)
    (hx : Converges T X x) (hf : Converges T F f)
    (hc : ∀ τ ∈ Ico 0 T, ∀ n, ∀ᶠ N in atTop,
      ContinuousOn (fun t => F N t n) (Icc 0 τ))
    (ht : t ∈ Ico 0 T) (n : ℕ) :
    x t n = x 0 n + ∫ s in (0 : ℝ)..t, f s n := by
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  have hcont := hc t ht n
  have hu := hf t ht n
  rw [← uIcc_of_le ht.1] at hu hcont
  have hint := hu.tendsto_intervalIntegral_of_continuousOn (μ := volume) hcont
  have eq : (fun N => ∫ s in (0 : ℝ)..t, F N s n) =ᶠ[atTop]
      fun N => X N t n - X N 0 n := by
    filter_upwards [hcont] with N hN
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h N s n) hN.intervalIntegrable
  exact (sub_eq_iff_eq_add'.mp
    (tendsto_nhds_unique (hint.congr' eq) ((hx.coord ht n).sub (hx.coord h0 n))).symm)

/-- Differentiate the limit equations on the closed intervals, then pass to the
right half-line at zero and to the two-sided derivative at positive times. -/
theorem equations
    (h : ∀ N t n, HasDerivAt (fun s => X N s n) (F N t n) t)
    (hx : Converges T X x) (hf : Converges T F f)
    (hc : ∀ τ ∈ Ico 0 T, ∀ n, ∀ᶠ N in atTop,
      ContinuousOn (fun t => F N t n) (Icc 0 τ)) :
    ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => x s n) (f t n) (Ici 0) t := by
  intro t ht n
  obtain ⟨τ, htτ, hτT⟩ := exists_between ht.2
  have hτ : τ ∈ Ico 0 T := ⟨ht.1.trans htτ.le, hτT⟩
  have htc : t ∈ Icc 0 τ := ⟨ht.1, htτ.le⟩
  have : Fact (t ∈ Icc 0 τ) := ⟨htc⟩
  have hcont := (hf τ hτ n).continuousOn (hc τ hτ n).frequently
  have hi : IntervalIntegrable (fun r => f r n) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hcont.mono (Icc_subset_Icc_right htτ.le)
  have hm : StronglyMeasurableAtFilter (fun r => f r n) (𝓝[Icc 0 τ] t) volume :=
    ⟨Icc 0 τ, self_mem_nhdsWithin, hcont.aestronglyMeasurable measurableSet_Icc⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 τ)
    (t := Icc 0 τ) hi hm (hcont t htc)
  apply HasDerivWithinAt.mono_of_mem_nhdsWithin (t := Icc 0 τ)
  · apply (hd.const_add (x 0 n)).congr
    · exact fun s hs => integral_equation h hx hf hc ⟨hs.1, hs.2.trans_lt hτT⟩ n
    · exact integral_equation h hx hf hc ht n
  · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htτ))

/-- The first equation only uses the convergence of the two coordinate sequences. -/
theorem deriv_x
    (h : ∀ N t n, HasDerivAt (fun s => X N s n) (freq n * V N t n) t)
    (hx : Converges T X x) (hv : Converges T V v)
    (hvc : ∀ N n, Continuous (fun s => V N s n)) :
    ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => x s n) (freq n * v t n) (Ici 0) t := by
  have hlim (τ : ℝ) (hτ : τ ∈ Ico 0 T) (n : ℕ) :=
    (OnInterval.const (tendsto_const_nhds (x := freq n))).mul
      (OnInterval.of_continuous (hv τ hτ n) (fun N => hvc N n))
  exact equations (F := fun N t n => freq n * V N t n) (f := fun t n => freq n * v t n)
    h hx (fun τ hτ n => (hlim τ hτ n).uniform) (fun τ hτ n => (hlim τ hτ n).continuous)

end Equations

variable {b : ℕ → ℝ} {b' : ℝ}

/-- Closure of the modal system under convergence on successive compact intervals.
The offset may vary with the truncation, but is fixed along each trajectory. -/
theorem modalSolution (hb : Tendsto b atTop (𝓝 b'))
    (hdx : ∀ N t n, HasDerivAt (fun s => X N s n) (freq n * V N t n) t)
    (hdv : ∀ N t n, HasDerivAt (fun s => V N s n)
      (-freq n * (b N + modalStrain (X N) t) * X N t n) t)
    (hx : Converges T X x) (hv : Converges T V v)
    (hX : Majorant T X) (hV : Majorant T V) : ModalSolution b' T x v := by
  have hxc (N n : ℕ) : Continuous (fun s => X N s n) :=
    continuous_iff_continuousAt.mpr fun t => (hdx N t n).continuousAt
  have hvc (N n : ℕ) : Continuous (fun s => V N s n) :=
    continuous_iff_continuousAt.mpr fun t => (hdv N t n).continuousAt
  refine ⟨hx.rapidOn hX, hv.rapidOn hV, deriv_x hdx hx hv hvc, ?_⟩
  have hlim (τ : ℝ) (hτ : τ ∈ Ico 0 T) (n : ℕ) :=
    ((OnInterval.const (tendsto_const_nhds (x := -freq n))).mul
      ((OnInterval.const hb).add (strain_path hx hX hxc hτ))).mul
      (OnInterval.of_continuous (hx τ hτ n) (fun N => hxc N n))
  exact equations (F := fun N t n => -freq n * (b N + modalStrain (X N) t) * X N t n)
    (f := fun t n => -freq n * (b' + modalStrain x t) * x t n)
    hdv hv (fun τ hτ n => (hlim τ hτ n).uniform) (fun τ hτ n => (hlim τ hτ n).continuous)

/-- The coordinate squares are summable on the entire time interval for all
sufficiently large truncations. -/
theorem Majorant.summable_sq_eventually (hX : Majorant T X) (hτ : τ ∈ Ico 0 T) :
    ∀ᶠ N in atTop, ∀ t ∈ Icc 0 τ, Summable (fun n => X N t n ^ 2) := by
  obtain ⟨M, hM, hm⟩ := hX.squared hτ
  filter_upwards [hm] with N hN t ht
  exact .of_norm_bounded hM (hN t ht)

/-- The series defining the strain of the limit is genuinely convergent. -/
theorem Converges.summable_sq (hx : Converges T X x) (hX : Majorant T X)
    (ht : t ∈ Ico 0 T) : Summable (fun n => x t n ^ 2) := by
  obtain ⟨M, hM, hm⟩ := hX.squared ht
  exact .of_norm_bounded hM fun n => le_of_tendsto ((hx.coord ht n).pow 2).norm
    (hm.mono fun N hN => hN t ⟨ht.1, le_rfl⟩ n)

/-- Convergence of the doubled energy at any fixed preterminal time. -/
theorem energy_tendsto (hb : Tendsto b atTop (𝓝 b'))
    (hx : Converges T X x) (hv : Converges T V v)
    (hX : Majorant T X) (hV : Majorant T V) (ht : t ∈ Ico 0 T) :
    Tendsto (fun N => modalEnergy (b N) (X N) (V N) t) atTop
      (𝓝 (modalEnergy b' x v t)) := by
  have hs := strain_tendsto hx hX ht
  exact ((strain_tendsto hv hV ht).add (hb.mul hs)).add ((hs.pow 2).div_const 2)

/-- The energy formula before the final change of space and time scales.
Both offsets are limits of constants attached to entire finite trajectories. -/
theorem energy_eq {B G : ℕ → ℝ} {B' G' β E : ℝ}
    (hB : Tendsto B atTop (𝓝 B')) (hG : Tendsto G atTop (𝓝 G'))
    (hx : Converges T X x) (hv : Converges T V v)
    (hX : Majorant T X) (hV : Majorant T V)
    (hE : ∀ N t, modalEnergy (β - B N) (X N) (V N) t =
      E + G N + β * B N - B N ^ 2 / 2)
    (ht : t ∈ Ico 0 T) :
    modalEnergy (β - B') x v t = E + G' + β * B' - B' ^ 2 / 2 := by
  exact tendsto_nhds_unique_of_eventuallyEq
    (energy_tendsto (hB.const_sub β) hx hv hX hV ht)
    (((hG.const_add E).add (hB.const_mul β)).sub ((hB.pow 2).div_const 2))
    (Eventually.of_forall fun N => hE N t)

end Kirchhoff.Analysis.Limit
