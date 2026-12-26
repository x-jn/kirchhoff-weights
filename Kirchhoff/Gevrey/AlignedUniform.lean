module

public import Kirchhoff.Gevrey.AlignedPhase
public import Kirchhoff.Gevrey.ScaleWindow
public import Kirchhoff.Gevrey.ScaleDecay

@[expose] public section

/-!
# Uniform angle bounds on the logarithmic clock

The constants for the two phase estimates are fixed before J. The
observation set may be chosen after J, and different solutions may
supply different transfer arrays. Once the estimates hold one common
integer list works simultaneously for the whole set.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Aligned

open Cascade Cascade.Trial Cascade.BandLimit Filter
open Cascade.HalfStay (Route)
open Causal (budget Window)

variable {p : Route} {K J : ℕ} {a : ℝ} {L : Shift} {C D ε ν : ℝ}

theorem long_eventually (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < Scale.ratio a L) (K : ℕ) :
    ∀ᶠ J : ℕ in atTop, ∀ j, 12 * (budget K + 2) ≤ Scale.base a L J j := by
  filter_upwards [eventually_ge_atTop (12 * (budget K + 2))] with J hJ j
  refine (hJ.trans (Nat.le_self_pow (by decide : 2 ≠ 0) J)).trans ?_
  have hh : (J:ℝ)^2 ≤ Scale.base a L J j := by
    rw [Scale.cast_base]
    exact Scale.H_sq_le ha hL hg _ _
  exact_mod_cast hh

theorem tail_eventually (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < Scale.ratio a L)
    (hν : 0 < ν) (K : ℕ) :
    ∀ᶠ J : ℕ in atTop, ∀ {w}, Window K (Scale.base a L J) w → ∀ m,
      Real.exp (-(ν/3) * w m) ≤ Scale.tol a J (m/4) := by
  have hν' : 0 < ν/3 := by positivity
  have ha' := zero_lt_one.trans ha
  filter_upwards [Scale.eventually_point ha hL hg hν' ha' 1] with J hJ w hw m
  have h₁ : Real.exp (-(ν/3) * w m) ≤ Scale.rad a L (ν/3) J (m/4) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Scale.window_lower hw m) (by linarith))
  have h₂ := hJ (m/4)
  rw [pow_one] at h₂
  have h₃ := h₂.trans (mul_le_of_le_one_right (Scale.eps_pos J).le
    (pow_le_one₀ (by norm_num) (by norm_num)))
  apply h₁.trans
  apply le_of_mul_le_mul_left _ (pow_pos ha' (m/4))
  rw [Scale.tol_cancel ha']
  exact h₃

/-- Every prescribed lower waiting bound eventually holds on the common
table, including its one shortened final mark. -/
theorem common_large {a b base : ℕ → ℕ} {n : ℕ}
    (ha : Window K base a) (hb : Window K base b) (h : ∀ j, 2*n ≤ base j)
    (m j : ℕ) : n ≤ common base m a b j := by
  have h₁ := (Finset.mem_Icc.mp (ha j)).1
  have h₂ := (Finset.mem_Icc.mp (hb j)).1
  have := h j
  unfold common
  split <;> omega

theorem common_eventually (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < Scale.ratio a L) (K n : ℕ) :
    ∀ᶠ J : ℕ in atTop, ∀ {u v}, Window K (Scale.base a L J) u →
      Window K (Scale.base a L J) v → ∀ m j, n ≤ common (Scale.base a L J) m u v j := by
  filter_upwards [eventually_ge_atTop (2*n)] with J hJ u v hu hv
  apply common_large hu hv
  intro j
  refine (hJ.trans (Nat.le_self_pow (by decide : 2 ≠ 0) J)).trans ?_
  have hh : (J:ℝ)^2 ≤ Scale.base a L J j := by
    rw [Scale.cast_base]
    exact Scale.H_sq_le ha hL hg _ _
  exact_mod_cast hh

/-- Constants C and D respectively bound the one-cell error against a
nominal step and the difference at two aligned actual sources. -/
theorem Spectrum.eventually_stepComparison (c : Spectrum p K)
    (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < Scale.ratio a L)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ runs : Set Causal.Run,
      Transfers p K (Scale.base a L J) runs (C * Scale.eps J)
        (fun m => D * Scale.tol a J (m/4)) →
      Causal.StepComparison p.model K (Scale.base a L J) runs ε := by
  have hc := zero_le_one.trans c.one
  have hd := zero_le_one.trans c.bound
  have hδ := Scale.eventually_eps C c.radius
  have he := Scale.eventually_angle_error ha hL hg K
    (show 0 ≤ c.C * (2*D + 2*c.D) by positivity) (c.C*C) hε
  filter_upwards [long_eventually ha hL hg K,tail_eventually ha hL hg c.positive K,
    hδ,he] with J hl ht hγ hJ runs h
  apply h.stepComparison c hl (mul_nonneg hC (Scale.eps_pos J).le) hγ
  intro w hw j m hjm
  apply hJ hw (Nat.div_le_div_right hjm)
  · unfold error
    have hh := mul_le_mul_of_nonneg_left (ht hw m) (show 0 ≤ 2*c.D by positivity)
    exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl (2*(D*Scale.tol a J (m/4)))) hh) hc).trans_eq (by ring)
  · exact le_of_eq (by ring)

theorem eventually_stepComparison (h : p.Returns K) (hf : (p.recorded K).Finite)
    (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < Scale.ratio a L)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ runs : Set Causal.Run,
      Transfers p K (Scale.base a L J) runs (C * Scale.eps J)
        (fun m => D * Scale.tol a J (m/4)) →
      Causal.StepComparison p.model K (Scale.base a L J) runs ε := by
  obtain ⟨c⟩ := spectrum h hf
  exact c.eventually_stepComparison ha hL hg hC hD hε

universe u

/-- The clipping floor and half-stay tolerance are fixed before any
constants in the comparison on clipped solutions, including the cost
of the reciprocal clipping floor. -/
theorem select_trial (h : p.Returns K) (hf : (p.recorded K).Finite) (hm : p.model.FiniteTypes K)
    (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < Scale.ratio a L) :
    ∃ τ c b : ℝ, 0 < τ ∧ 0 < c ∧ 0 < b ∧ b ≤ 1/4 ∧
      ∀ C D : ℝ, 0 ≤ C → 0 ≤ D → ∀ᶠ J : ℕ in atTop,
      ∀ (X : (ℕ → ℕ) → ℕ → Type u) (phase : ∀ n N, X n N → Causal.Phases) (N₀ : ℕ)
        (P : ∀ n N, X n N → ∀ i : Label, i.1 ≤ N → BandSide → Causal.Chronology),
      (∀ n, Window K (Scale.base a L J) n → ∀ N, N₀ ≤ N → Nonempty (X n N)) →
      Transfers p K (Scale.base a L J) (Causal.observations X phase N₀) (C * Scale.eps J)
        (fun m => D * Scale.tol a J (m/4)) →
      (∀ n, Window K (Scale.base a L J) n → ∀ N, N₀ ≤ N → ∀ z : X n N,
        ∀ i : Label, ∀ hi : i.1 ≤ N, ∀ d : BandSide,
          Causal.Band.Fits p.model K (Causal.observe X phase n N z) i d τ (P n N z i hi d).band) →
      ∃ n : ℕ → ℕ, Window K (Scale.base a L J) n ∧ ∀ N, N₀ ≤ N → Nonempty (X n N) ∧
        ∀ z : X n N,
          (∀ m, ∀ t ∈ finiteTests K N p.model.H m,
            Causal.Pass p.model c (Causal.observe X phase n N z) m t) ∧
            ∀ i : Label, ∀ hi : i.1 ≤ N, ∀ d : BandSide, (P n N z i hi d).Unclipped b := by
  obtain ⟨ε,τ,c,b,hε,hτ,hc,hb,hb',hs⟩ := Causal.select_trial.{u} hm
  refine ⟨τ,c,b,hτ,hc,hb,hb',?_⟩
  intro C D hC hD
  filter_upwards [eventually_stepComparison h hf ha hL hg hC hD hε] with
    J hJ X phase N₀ P hex hc' hfit
  exact hs _ X phase N₀ P hex (hJ _ hc') hfit

end Kirchhoff.Gevrey.Aligned
