module

public import Damping.ArcsFlow
public import Kirchhoff.Slow.LocalFlow
public import Kirchhoff.Certificate.EventDiff

@[expose] public section

/-!
# Local smoothness of stopped finite-dimensional trajectories

A single cutoff works for all trajectories in a bounded neighborhood.
The proof uses uniqueness on the closed time interval, including initial
and terminal points at which only relative derivatives are required.
No derivative of the cutoff enters any of the uniform estimates.
-/

noncomputable section

namespace Damping.Arcs

open Set Filter Kirchhoff
open scoped ContDiff Topology

variable {E Z Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem mixed_derivative {f g : Z → Y} {x : Z} {C : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hC : 0 ≤ C)
    (hm : ∀ᶠ z in 𝓝 x, ‖f z - f x - (g z - g x)‖ ≤ C * ‖z-x‖) :
    ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ C := by
  have hh := (hf.differentiableAt (by simp)).hasFDerivAt.sub
    (hg.differentiableAt (by simp)).hasFDerivAt
  apply hh.le_of_lip' hC
  filter_upwards [hm] with z hz
  simp only [Pi.sub_apply]
  rw [show f z - g z - (f x - g x) = f z - f x - (g z - g x) by abel]
  exact hz

variable [FiniteDimensional ℝ E]

theorem smooth_solver {F : E → E} (hF : ContDiff ℝ ∞ F) (R : ℝ) :
    ∃ Φ : E × ℝ → E, ContDiff ℝ ∞ Φ ∧
      ∀ (u : ℝ → E) (T : ℝ), Solves F u (Icc 0 T) →
        (∀ t ∈ Icc 0 T, ‖u t‖ ≤ R) → ∀ t ∈ Icc 0 T, Φ (u 0, t) = u t := by
  let K : Set (E × E) := (fun y => ((0:E), y)) '' Metric.closedBall (0:E) R
  have hK : IsCompact K := (isCompact_closedBall _ _).image
    (continuous_const.prodMk continuous_id)
  have hf : ContDiff ℝ ∞ (fun w : E × E => F w.2) := hF.comp contDiff_snd
  obtain ⟨G, hG, hg, W, _, hW, _, he⟩ :=
    Slow.LocalFlow.exists_compact_extension hK isOpen_univ (subset_univ K) hf.contDiffOn
  obtain ⟨φ, hφ, hz, hd, _, _⟩ := SmoothFlow.exists_flow_of_hasCompactSupport hG hg

  refine ⟨fun w => φ 0 w.1 w.2,
    hφ.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd), ?_⟩
  intro u T hu hr t ht
  have hG₀ : ContDiff ℝ 1 (fun y => G (0, y)) :=
    (hG.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have h₁ : Solves (fun y => G (0, y)) (φ 0 (u 0)) (Icc 0 T) :=
    fun _ _ => (hd _ _ _).hasDerivWithinAt
  have h₂ : Solves (fun y => G (0, y)) u (Icc 0 T) := by
    intro s hs
    have hk : (0, u s) ∈ K :=
      ⟨u s, by simpa only [Metric.mem_closedBall, dist_zero_right] using hr s hs, rfl⟩
    exact (hu s hs).congr_deriv (he (hW hk)).symm
  exact h₁.unique h₂ hG₀ (hz _ _) ht

/-- The window is common to a neighborhood of inputs. The chosen
arrival is a priori only a function, with no continuity assumed. -/
theorem smooth_stopped [CompleteSpace Z] {F : E → E} {g : E → ℝ}
    {R T l r a : ℝ} {x : Z} {u : Z → ℝ → E} {D : Z → ℝ}
    (hF : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ g)
    (hi : ContDiffAt ℝ ∞ (fun z => u z 0) x)
    (hw : Ioo l r ⊆ Ioo (0:ℝ) T)
    (hs : ∀ᶠ z in 𝓝 x, Solves F (u z) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ‖u z t‖ ≤ R) ∧ D z ∈ Ioo l r ∧ g (u z (D z)) = 0 ∧
      ∀ t ∈ Ioo l r, g (u z t) = 0 → t = D z)
    (hd : HasDerivAt (fun t => g (u x t)) a (D x)) (ha : a ≠ 0) :
    ContDiffAt ℝ ∞ D x ∧ ContDiffAt ℝ ∞ (fun z => u z (D z)) x := by
  obtain ⟨Φ, hΦ, hq⟩ := smooth_solver hF R
  let p : Z × ℝ → ℝ := fun w => g (Φ (u w.1 0, w.2))
  have hp : ContDiffAt ℝ ∞ p (x, D x) :=
    hg.contDiffAt.comp _ (hΦ.contDiffAt.comp _
      ((hi.comp (x, D x) contDiffAt_fst).prodMk contDiffAt_snd))
  obtain ⟨hx, hr, hD, hz, _⟩ := hs.self_of_nhds
  have ht := hw hD
  have hroot : p (x, D x) = 0 :=
    (congrArg g (hq _ _ hx hr _ (Ioo_subset_Icc_self ht))).trans hz

  have hd' : HasDerivAt (fun t => p (x,t)) a (D x) := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with t h'
    exact congrArg g (hq _ _ hx hr _ h')
  obtain ⟨τ, hτ, hc, hzero, _⟩ := Certificate.Event.exists_time hp hroot hd' ha
  have hn : ∀ᶠ z in 𝓝 x, τ z ∈ Ioo l r :=
    hc.continuousAt.eventually (isOpen_Ioo.mem_nhds (hτ.symm ▸ hD))
  have he : D =ᶠ[𝓝 x] τ := by
    filter_upwards [hs, hn, hzero] with z h hτ' hz'
    refine (h.2.2.2.2 _ hτ' ?_).symm
    exact (congrArg g (hq _ _ h.1 h.2.1 _ (Ioo_subset_Icc_self (hw hτ')))).symm.trans hz'
  have hc' := hc.congr_of_eventuallyEq he
  refine ⟨hc', ?_⟩
  have hcomp : ContDiffAt ℝ ∞ (fun z => Φ (u z 0, D z)) x :=
    hΦ.contDiffAt.comp _ (hi.prodMk hc')
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hs] with z h
  exact (hq _ _ h.1 h.2.1 _ (Ioo_subset_Icc_self (hw h.2.2.1))).symm

end Damping.Arcs
