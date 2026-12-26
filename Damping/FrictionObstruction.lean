module

public import Damping.Friction
public import Damping.FrictionData
public import Damping.FrictionRealization
public import Damping.FrictionClassical
public import Damping.FrictionUniqueness

@[expose] public section

/-!
# The obstruction in the real Dirichlet graph spaces

All conclusions here concern one pair of vectors chosen for a fixed ε.
The smooth field represents the strong solution on its whole interval.
No competing path in (4.3) can even attain the terminal time.
-/

noncomputable section
open Set Filter MeasureTheory Kirchhoff Kirchhoff.Dirichlet
open scoped Topology

namespace Damping.Friction

open Damping.String

variable {ε T : ℝ} {x y : StringSpace} {w : ℝ → ℝ → ℝ}
  {u₀ v₀ : ℕ → ℝ} {u v : ℝ → ℕ → ℝ}

/-- All conclusions that use only higher-norm blow-up of the normalized
solution. The energy trace has its own hypothesis in FrictionTrace. -/
structure Obstruction (ε T : ℝ) (x y : StringSpace) (w : ℝ → ℝ → ℝ) : Prop where
  positive : 0 < T
  exponential : ∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r → ExpDomain s r x ∧ ExpDomain s r y
  smooth : ∀ q : ℝ, 0 ≤ q → (∃ a, Power q x a) ∧ (∃ b, Power q y b)
  classical : ClassicalString ε T w (initialField (sineCoord x)) (initialField (sineCoord y))
  strong : ∃ U : ℝ → StringSpace, IsStrong ε (Ico 0 T) x y U ∧
    ∀ t ∈ Ico 0 T, U t =ᵐ[stringMeasure] w t ∧
      derivWithin U (Ico 0 T) t =ᵐ[stringMeasure] velocity w t
  blowup : ∀ b : ℝ, 0 < b →
    Tendsto (fun t => normSq (1/2 + b) (w t) + normSq b (velocity w t)) (𝓝[<] T) atTop
  maximal : ∀ J : Set ℝ, J.OrdConnected → UniqueDiffOn ℝ J → T ∈ J →
    ¬ ∃ W, IsStrong ε J x y W

theorem Obstruction.no_global (h : Obstruction ε T x y w) :
    ¬ ∃ W, IsStrong ε (Ici 0) x y W :=
  h.maximal _ ordConnected_Ici (uniqueDiffOn_Ici 0) h.positive.le

theorem Obstruction.no_endpoint (h : Obstruction ε T x y w) :
    ¬ ∃ W, IsStrong ε (Icc 0 T) x y W :=
  h.maximal _ ordConnected_Icc (uniqueDiffOn_Icc h.positive) (right_mem_Icc.mpr h.positive.le)

theorem Obstruction.lifespan (h : Obstruction ε T x y w) :
    IsGreatest {S : ℝ | ∃ U, IsStrong ε (Ico 0 S) x y U} T := by
  obtain ⟨U,hU,_⟩ := h.strong
  refine ⟨⟨U,hU⟩, fun S hS => le_of_not_gt ?_⟩
  intro hlt
  exact h.maximal _ ordConnected_Ico (uniqueDiffOn_Ico 0 S) ⟨h.positive.le,hlt⟩ hS

theorem AllRadii.smooth {a : ℕ → ℝ} (h : AllRadii a) : SmoothData a :=
  smooth_of_gevrey (by norm_num) (h.gevrey 2 (by norm_num))

/-- Pass from physical modal data to the actual pair of functions in L².
The velocity in the vector solution is the derivative of its displacement. -/
theorem Physical.obstruction (he : 0 < ε)
    (h : Physical ε (Ico 0 T) u₀ v₀ u v)
    (ha : AllRadii u₀) (hb : AllRadii v₀)
    (hu : RapidOn T (positiveModes u)) (hv : RapidOn T (positiveModes v))
    (hr : SmoothRealization T u v) (hl : Blowup T u v) :
    ∃ x y : StringSpace, ⇑(sineCoord x) = u₀ ∧ ⇑(sineCoord y) = v₀ ∧
      Obstruction ε T x y (wave u) := by
  obtain ⟨U,V,W,D,B,A,hs,hrep⟩ := h.realize he hu hv
  have hd : DirichletStrong ε (Ico 0 T) (U 0) (V 0) U V W D B A := by
    rw [dirichlet_iff, hs.initialU, hs.initialV]
    exact hs
  have h₀ : AllRadii (sineCoord (U 0)) := hs.initialU.symm ▸ ha
  have h₁ : AllRadii (sineCoord (V 0)) := hs.initialV.symm ▸ hb
  have hp : Physical ε (Ico 0 T) (sineCoord (U 0)) (sineCoord (V 0)) u v := by
    rw [hs.initialU,hs.initialV]
    exact h
  refine ⟨U 0,V 0,hs.initialU,hs.initialV,hl.1,
    fun s hs r hr => ⟨h₀.domain s hs r hr, h₁.domain s hs r hr⟩,
    fun q hq => ⟨smooth_domains h₀.smooth q hq,smooth_domains h₁.smooth q hq⟩,
    hp.classical he hu hv hr, ⟨U, hd.isStrong (uniqueDiffOn_Ico 0 T), ?_⟩,
    h.wave_blowup he hu hv hl,
    fun _ hJ hJ' hT => hp.no_strong_extension he hl hJ hJ' hT⟩
  intro t ht
  rw [(hd.dU t ht).derivWithin (uniqueDiffOn_Ico 0 T t ht), h.wave_velocity he hu hv ht]
  exact ⟨wave_represents hu ht (hrep t ht).1, wave_represents hv ht (hrep t ht).2⟩

/-- Change time, velocity, and interval simultaneously. The normalized
equation has 2δ = 1/√ε, and all orders and radii use this one solution. -/
theorem obstruction_of_normalized (he : 0 < ε)
    (hs : Solves (fun _ => delta ε) (Ico 0 T) u₀ v₀ u v)
    (ha : AllRadii u₀) (hb : AllRadii v₀)
    (hr : SmoothRealization T u v) (hl : Blowup T u v) :
    ∃ x y : StringSpace, ⇑(sineCoord x) = u₀ ∧ ⇑(sineCoord y) = vel (speed ε) v₀ ∧
      Obstruction ε (Real.sqrt ε * T) x y (wave (posAt (speed ε) u)) := by
  obtain ⟨hu,hv⟩ := hs.rapid (fun _ => (delta_pos he).le) ha.smooth hb.smooth
    hs.stiffness_control
  have hp := to_physical he hl.1 hs
  have hk := speed_pos he
  rw [← scale_interval] at hp ⊢
  exact hp.obstruction he ha (hb.vel _) (rapid_time hk hu) (rapid_velocity hk hv)
    (scale_realization hk hr) (scale_blowup hk hl)

end Damping.Friction
