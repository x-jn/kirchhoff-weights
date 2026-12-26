module

public import Damping.ArcsReference

@[expose] public section

/-!
# One crossing window for the whole reference family

Compactness of the reference family enters only through numerical
lower bounds for the duration and transverse speeds and an upper
bound on the duration. In particular no window depends on a passive
frequency, on a waiting count or on the finite support.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff

structure WindowChoice (H T t₀ t₁ v u : ℝ) : Prop where
  width : 0 < u
  left : u ≤ t₀/2
  right : t₁ + u < T
  speed : ceiling H * activeSpeed (ceiling H) T * u ≤ v/3

variable {H T t₀ t₁ v u τ κ : ℝ}

theorem window_exists (H : ℝ) (ht : 0 < t₀) (hT : t₁ < T) (hv : 0 < v) :
    ∃ u, WindowChoice H T t₀ t₁ v u := by
  let L := ceiling H * activeSpeed (ceiling H) T
  let u := min (min (t₀/2) ((T-t₁)/2)) (v/3 / (1+|L|))
  have hgap := sub_pos.mpr hT
  have hu : 0 < u := by unfold u; positivity
  have h₁ : u ≤ min (t₀/2) ((T-t₁)/2) := min_le_left _ _
  have h₂ : u ≤ v/3 / (1+|L|) := min_le_right _ _
  obtain ⟨hl,hr⟩ := le_min_iff.mp h₁
  refine ⟨u,hu,hl,by linarith,?_⟩
  have hs := (le_div_iff₀ (by positivity : 0 < 1 + |L|)).mp h₂
  rw [mul_comm] at hs
  exact (mul_le_mul_of_nonneg_right
    ((le_abs_self L).trans (le_add_of_nonneg_left zero_le_one)) hu.le).trans hs

theorem WindowChoice.lower (h : WindowChoice H T t₀ t₁ v u) (hl : t₀ ≤ τ) :
    t₀/2 ≤ τ-u := by linarith only [h.left,hl]


theorem WindowChoice.gate (h : WindowChoice H T t₀ t₁ v u)
    (ht : 0 < t₀) (hv : 0 < v) (hκ : |κ| = 1) (hτ : τ ∈ Icc t₀ t₁) :
    Gate T τ u κ (v/3) :=
  ⟨hκ,by positivity,h.width,(half_pos ht).trans_le (h.lower hτ.1),
    (add_le_add hτ.2 le_rfl).trans_lt h.right⟩

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {β E σ m : ℝ} {η : ι → ℝ}
  {f g : ι → ℝ → ℝ} {i l : A} {b : Modal.Mark.Chart ↥A}

theorem reference_margin (hm : 0 < m) (hσ : |σ| = 1)
    (h : sample A f g 0 = start i σ β E b)
    (hs : m ≤ |g i.val 0|) : 2*(m/2)^2 ≤ Modal.Mark.margin β E 0 0 i b := by
  have he : g i.val 0 = σ * Real.sqrt (Modal.Mark.margin β E 0 0 i b) :=
    (congrArg (fun z : Modal.State ↥A => z.2 i) h).trans (start_low i σ β E b).2
  rw [he, abs_mul, hσ, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hs
  have hp := Real.sqrt_pos.mp (hm.trans_le hs)
  have hq := (Real.le_sqrt hm.le hp.le).mp hs
  linarith only [hq,sq_nonneg m]


theorem WindowChoice.reference (p : WindowChoice H T t₀ t₁ v u)
    (ht : 0 < t₀) (hv : 0 < v) (hm : 0 < m)
    (hσ : |σ| = 1) (hκ : |κ| = 1)
    (h : Bounded A β H T 0 0 η 0 f g)
    (h₀ : sample A f g 0 = start i σ β E b) (hs : m ≤ |g i.val 0|)
    (hτ : τ ∈ Icc t₀ t₁) (hx : f l.val τ = 0)
    (hν : v ≤ κ * (η l.val * g l.val τ)) :
    Reference A β H T E σ (m/2) τ u κ (v/3) η f g i l b :=
  ⟨h,h₀,reference_margin hm hσ h₀ hs,p.gate ht hv hκ hτ,hx,
    by linarith only [hν],p.speed⟩

/-- The ideal quantitative bounds used in the reference can be read
off a band and the undamped finite solution with a signed root. -/
theorem Band.reference_bound {B : Finset ι} {r : ℝ} {W L ρ d : ι → ℝ}
    (p : Band B A β H T r W L ρ d η)
    (hE : E ≤ H) (hm : 0 < m) (hσ : |σ| = 1)
    (h : IsArc A β η 0 f g (Icc 0 T))
    (h₀ : sample A f g 0 = start i σ β E b) (hs : m ≤ |g i.val 0|) :
    Bounded A β H T 0 0 η 0 f g := by
  refine ideal_bounded p.window.one p.window.time p.window.beta p.window.upper
    p.window.lower p.ideal p.square h ?_
  have hz := (by positivity : 0 ≤ 2*(m/2)^2).trans (reference_margin hm hσ h₀ hs)
  rw [← sample_energy,h₀,start_energy hσ hz]
  exact hE

end Damping.Arcs
