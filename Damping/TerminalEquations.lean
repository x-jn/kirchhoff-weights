module

public import Damping.TerminalData

@[expose] public section

/-!
# Closure of the damped modal equations on finite prefixes

For every compact interval the approximating equations need hold only
eventually on that interval. This permits a constant extension from finite
motions, without imposing any dynamics after a truncation stops.
Adapted from Jianuo Xu, Kirchhoff/Analysis/Limit.lean,
ce2beb3e420baa4b9fc26f1520cacfe27ef0c743 (CC BY 4.0).
-/

noncomputable section
namespace Damping.Terminal

open Kirchhoff Set Filter MeasureTheory
open Kirchhoff.Analysis.Limit
open scoped Topology

/-- The first order system in x = λû and v = û' before normalization. -/
structure Modes (β : ℝ) (γ : ℝ → ℝ) (T : ℝ) (x v : ℝ → ℕ → ℝ) : Prop where
  rapidX : RapidOn T x
  rapidV : RapidOn T v
  dx : ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => x s n) (freq n * v t n) (Ici 0) t
  dv : ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => v s n)
    (-freq n * (β + modalStrain x t) * x t n -
      2 * Real.sqrt β * γ (freq n) * v t n) (Ici 0) t

def PrefixDeriv (T : ℝ) (X F : ℕ → ℝ → ℕ → ℝ) : Prop :=
  ∀ τ ∈ Ico 0 T, ∀ n, ∀ᶠ N in atTop, ∀ t ∈ Icc 0 τ,
    HasDerivWithinAt (fun s => X N s n) (F N t n) (Icc 0 τ) t

variable {T t β : ℝ} {γ : ℝ → ℝ}
  {X V : ℕ → ℝ → ℕ → ℝ} {x v : ℝ → ℕ → ℝ}

section Equations

variable {F : ℕ → ℝ → ℕ → ℝ} {f : ℝ → ℕ → ℝ}

/-- The interval-integral form of each mode equation, including the initial value. -/
theorem integral_equation
    (h : PrefixDeriv T X F)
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
    filter_upwards [hcont,h t ht n] with N hN hd
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (f := fun s => X N s n) _ _ hN.intervalIntegrable
    · exact fun s hs => (hd s hs).continuousWithinAt
    · exact fun s hs => (hd s (mem_Icc_of_Ioo hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  exact (sub_eq_iff_eq_add'.mp
    (tendsto_nhds_unique (hint.congr' eq) ((hx.coord ht n).sub (hx.coord h0 n))).symm)

/-- Differentiate the limit equations on the closed intervals, then pass to the
right half-line at zero and to the two-sided derivative at positive times. -/
theorem equations
    (h : PrefixDeriv T X F)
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

end Equations

theorem modes_of_prefix
    (hdx : PrefixDeriv T X (fun N t n => freq n * V N t n))
    (hdv : PrefixDeriv T V (fun N t n =>
      -freq n * (β + modalStrain (X N) t) * X N t n -
        2 * Real.sqrt β * γ (freq n) * V N t n))
    (hxc : ∀ N n, Continuous (fun t => X N t n))
    (hvc : ∀ N n, Continuous (fun t => V N t n))
    (hx : Converges T X x) (hv : Converges T V v)
    (hX : Majorant T X) (hV : Majorant T V) : Modes β γ T x v := by
  refine ⟨hx.rapidOn hX, hv.rapidOn hV, ?_, ?_⟩
  · apply equations (f := fun t n => freq n * v t n) hdx hx
    · exact fun τ hτ n =>
        (@Real.uniformContinuous_const_mul (freq n)).comp_tendstoUniformlyOn (hv τ hτ n)
    · exact fun _ _ n => Eventually.of_forall fun N =>
        (continuous_const.mul (hvc N n)).continuousOn
  · obtain ⟨hlim,hcont⟩ := composition_tendsto (m := fun s : ℝ => β + s)
      (fun _ _ => (continuous_const.add continuous_id).continuousAt) hX hx hxc
    apply equations (f := fun t n => -freq n * (β + modalStrain x t) * x t n -
      2 * Real.sqrt β * γ (freq n) * v t n) hdv hv
    · intro τ hτ n
      exact (hlim τ hτ n).sub ((@Real.uniformContinuous_const_mul
        (2 * Real.sqrt β * γ (freq n))).comp_tendstoUniformlyOn (hv τ hτ n))
    · intro τ hτ n
      filter_upwards [hcont τ hτ n] with N hc
      exact hc.sub (continuous_const.mul (hvc N n)).continuousOn

end Damping.Terminal
