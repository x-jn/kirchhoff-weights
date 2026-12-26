module

public import Kirchhoff.Slow.Arc
public import Kirchhoff.Slow.Section

@[expose] public section

/-!
# Transverse flight times and the quadratic detuning substitution

We work first with an independent parameter in the second-order error.
The fast return is constant on the slice where this parameter vanishes.
Restriction to the parabola recovers the exact system, an exact quadratic
factor and a vanishing first derivative in the detuning.
-/

noncomputable section
open Real Filter Topology Set
open scoped ContDiff

namespace Kirchhoff.Slow.Flight

open Certificate.Event

section FirstTime

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : P × ℝ → ℝ} {x : P} {T a b : ℝ}

def slope (p : P × ℝ → ℝ) (w : P × ℝ) : ℝ := fderiv ℝ p w (0, 1)

theorem slope_deriv {w : P × ℝ} (h : ContDiffAt ℝ ∞ p w) :
    HasDerivAt (fun t => p (w.1, t)) (slope p w) w.2 := by
  have hd := (hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id' w.2)
  exact (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt w.2 hd

theorem slope_continuous {w : P × ℝ} (h : ContDiffAt ℝ ∞ p w) :
    ContinuousAt (slope p) w :=
  (h.continuousAt_fderiv (by simp)).clm_apply continuousAt_const

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem firstTime_early (p : P × ℝ → ℝ) (x : P) :
    ∀ t ∈ Ioo 0 (firstTime p x), p (x, t) ≠ 0 := by
  rintro t ⟨ht, hT⟩ he
  exact hT.not_ge (csInf_le (s := {s : ℝ | 0 < s ∧ p (x, s) = 0})
    ⟨0, fun _ hs => hs.1.le⟩ ⟨ht, he⟩)

/-- A transverse first return stays transverse on a neighborhood of the
reference data. The assertion on the entire neighborhood lets us divide
smooth differences by a parameter without any loss of derivatives. -/
theorem smooth_firstTime_near [CompleteSpace P]
    (hs : ∀ᶠ y in 𝓝 x, ∀ t : ℝ, ContDiffAt ℝ ∞ p (y, t))
    (h0 : ∀ᶠ y in 𝓝 x, p (y, 0) = 0)
    (ha : HasDerivAt (fun t => p (x, t)) a 0) (ha' : a ≠ 0)
    (hT : 0 < T) (hr : p (x, T) = 0)
    (hb : HasDerivAt (fun t => p (x, t)) b T) (hb' : b ≠ 0)
    (he : ∀ t ∈ Ioo 0 T, p (x, t) ≠ 0) :
    firstTime p x = T ∧ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (firstTime p) y ∧
      0 < firstTime p y ∧ p (y, firstTime p y) = 0 ∧ slope p (y, firstTime p y) ≠ 0 := by
  have hx := hs.self_of_nhds
  obtain ⟨hτ, hsm, hz⟩ := firstTime_smooth (hx 0) h0 ha ha' (hx T) hT hr hb hb'
    (fun t _ => (hx t).continuousAt) he
  have hd₀ : slope p (x, 0) ≠ 0 := ((slope_deriv (hx 0)).unique ha).trans_ne ha'
  have hd₁ : slope p (x, T) ≠ 0 := ((slope_deriv (hx T)).unique hb).trans_ne hb'
  have h₀ : Tendsto (fun y => (y, (0 : ℝ))) (𝓝 x) (𝓝 (x, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h₁ : Tendsto (fun y => (y, firstTime p y)) (𝓝 x) (𝓝 (x, T)) := by
    rw [← hτ]
    exact tendsto_id.prodMk_nhds hsm.continuousAt.tendsto
  have hpos : ∀ᶠ y in 𝓝 x, 0 < firstTime p y :=
    continuousAt_const.eventually_lt hsm.continuousAt (by rwa [hτ])
  refine ⟨hτ, ?_⟩
  filter_upwards [hs, hz, eventually_eventually_nhds.mpr h0, hpos,
    h₀.eventually ((slope_continuous (hx 0)).eventually_ne hd₀),
    h₁.eventually ((slope_continuous (hx T)).eventually_ne hd₁)] with y hy hr hy0 ht hy₀ hy₁
  exact ⟨(firstTime_smooth (hy 0) hy0 (slope_deriv (hy 0)) hy₀ (hy _) ht hr
    (slope_deriv (hy _)) hy₁ (fun t _ => (hy t).continuousAt) (firstTime_early p y)).2.1,
    ht, hr, hy₁⟩

end FirstTime


section Quadratic

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℝ × (ℝ × X) → Y} {H : X → Y} {z : X}

def parabola (d : ℝ × X) : ℝ × (ℝ × X) := (d.1 ^ 2, d)

theorem smooth_parabola : ContDiff ℝ ∞ (parabola (X := X)) := by
  unfold parabola
  fun_prop

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
@[simp] theorem parabola_zero (x : X) : parabola (0, x) = (0, 0, x) := by
  simp [parabola]

theorem tendsto_parabola (x : X) :
    Tendsto parabola (𝓝 (0, x)) (𝓝 (0, 0, x)) := by
  simpa using (smooth_parabola.continuous.tendsto (0, x))

/-- Exact quadratic correction to an output constant along the zero slice.
The coefficient is smooth on a full open neighborhood of the slice point,
with no division at zero. -/
theorem quadratic_exact [CompleteSpace Y] {A : ℝ × X → Y}
    (hs : ∀ᶠ u in 𝓝 ((0, 0, z) : ℝ × ℝ × X), ContDiffAt ℝ ∞ F u)
    (hzero : ∀ᶠ d in 𝓝 ((0, z) : ℝ × X), F (0, d) = H d.2)
    (ha : ∀ᶠ d in 𝓝 ((0, z) : ℝ × X), A d = F (parabola d)) :
    ∃ R : ℝ × X → Y, ∀ᶠ d in 𝓝 ((0, z) : ℝ × X), ContDiffAt ℝ ∞ R d ∧
      A d = H d.2 + d.1 ^ 2 • R d := by
  obtain ⟨G, hg, heq⟩ := Arc.hadamard hs
  refine ⟨G ∘ parabola, ?_⟩
  filter_upwards [ha, hzero, (tendsto_parabola z).eventually hg,
    (tendsto_parabola z).eventually heq] with d had hzd hgd hed
  refine ⟨hgd.comp d smooth_parabola.contDiffAt, ?_⟩
  rw [had, hed]
  exact congrArg (· + d.1 ^ 2 • G (parabola d)) hzd

theorem quadratic_first {A R : ℝ × X → Y}
    (h : ∀ᶠ d in 𝓝 ((0, z) : ℝ × X), ContDiffAt ℝ ∞ R d ∧
      A d = H d.2 + d.1 ^ 2 • R d) :
    HasDerivAt (fun ε => A (ε, z)) 0 0 := by
  have hg := (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z)
  have hr := ((h.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hg)
  have hd := (hasDerivAt_const (0 : ℝ) (H z)).add
    (((hasDerivAt_id' (0 : ℝ)).pow 2).smul hr)
  have he : HasDerivAt (fun ε : ℝ => H z + ε ^ 2 • R (ε, z)) 0 0 := by
    exact hd.congr_deriv (by simp)
  exact he.congr_of_eventuallyEq ((hg.continuousAt.tendsto.eventually h).mono fun _ hw => hw.2)

end Quadratic

end Kirchhoff.Slow.Flight
