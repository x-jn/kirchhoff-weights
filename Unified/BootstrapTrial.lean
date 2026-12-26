module

public import Unified.BootstrapPhysical
public import Unified.BootstrapModel
public import Unified.BootstrapPrefix
public import Unified.Trial

@[expose] public section

/-! # Recovery from the fixed point of the extension box -/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors
open Cascade.Trial.Active (Periods)
open Restore Weights.Inverse Damping.Waits Metric

variable {σ : Type} {p M W K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α μ η β E f g A T B L κ C J H : ℝ}
    {b : Values p} {cuts : Cuts p σ}
    {ω δ : Label → ℝ} {ε : ℕ → ℝ} {U : ℕ → ℝ}
    {F G : Periods (S (p := p) (σ := σ))} {P : Reference c.m S (ℝ × ℝ)}
    {X : Parameters c.m (Forecast.State Label)} {Y : c.State}
    {Z : c.SideValues} {E₀ : Energy c.N}

def coarse (a μ H C J L : ℝ) := enlarged C J (L * (energyCap a H μ + 1))

theorem cap_nonneg (ha : 0 < a) (hμ : 0 < μ) (hH : 0 ≤ H) :
    0 ≤ energyCap a H μ := by
  have hp : 0 < 1 - Real.exp (-μ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hμ))
  unfold energyCap Damping.Extension.energyRadius
  positivity

theorem coarse_ge (ha : 0 < a) (hμ : 0 < μ) (hH : 0 ≤ H)
    (hJ : 0 ≤ J) (hL : 0 ≤ L) (C : ℝ) :
    C ≤ coarse a μ H C J L :=
  le_enlarged hJ (mul_nonneg hL (add_nonneg (cap_nonneg ha hμ hH) zero_le_one))

/-- The model need not satisfy matching at the new junction. The
assumption on its old prefix uses the small radius from the last stage.
The final cap on the active part does not depend on the trial radius. -/
theorem Improves.resolve
    (hi : Improves c a R α β E f g A T B κ (coarse a μ H C J L) C b cuts F G U P)
    (hs : PhysicalScale a R α β E A T η W U c.short c.long)
    (hp : Allowed c.short c.long W c.out)
    (hw : Ready a R α U c.short c.long K)
    (hq : ∀ l, 2*cutoff α c.short l ^ ((1:ℝ)/4) ≤ 1)
    (hshift : ShiftReady a R α β U c.short c.long)
    (hμ : 0 < μ) (hH : 0 ≤ H) (hJ : 0 ≤ J) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hP : Regular P I α L (closedBall (β,E) η))
    (hx : Clock.Models (c := c) (c.trial a R α μ H J E U K Y Z E₀) X α K)
    (hm : Prefix (kind := c.m.kind) (S₀ := c.short) (H₀ := c.long) (p := c.out)
      I a R α C U Y P (Clock.forecast (c := c) β X))
    (hin : ∀ e i, Clock.forecast (c := c) β X e i ∈ closedBall (β,E) η)
    (hω : ∀ l ∈ support (M+1), 0 < ω l)
    (hfreq : ∀ l ∈ support (M+1), |ω l| ≤ A * Damping.Waits.freq R a l.1)
    (hδ : ∀ l ∈ support (M+1), 0 ≤ δ l ∧ δ l ≤ |ω l| ∧ δ l ≤ U l.1)
    (hε : |ε 0| = 1) :
    let box := c.trial a R α μ H J E U K Y Z E₀
    ∀ (t : box.box) (runs : box.box → Restore.Run) (X₀ : box.box → c.State)
      (T₀ : box.box → Bands c.m S),
      box.Solves F G (fun y => c.activeOut (runs y)) X₀ T₀
        (fun y => c.transfer a R β ω δ (runs y)) (fun y => c.exponentAt a R δ (runs y))
        (fun y => c.cost a R δ (runs y)) t →
      c.Launched a R β ω δ ε t.val (runs t) → c.Stopped a R ω ε (runs t) →
      0 ≤ c.margin β t.val 0 → (∀ s < c.N, (runs t).D s ≤ T) →
      Defect c a R α β f g B b cuts U ε t.val (runs t) →
      BandsClose c.m F G (T₀ t) κ → FixedEnds c.m I (T₀ t) →
      SameEnds I (X₀ t) (target c β ε t.val P) →
      bound c a R α β U ε t.val P C := by
  intro box t runs X₀ T₀ hsol hl ht hmargin hd hdef hclose hfix hend
  have heq := Clock.equations_of_solves (c := c) hsol
  have he : t.val.2.2 0 = E := hsol.2.2.2.2.2.2.1
  have hsmall := c.small_box (α := α) (B := box) t (fun _ _ => rfl)
  have hdy : Dynamics c a R α β E A T U ω δ ε t.val (runs t) :=
    ⟨heq,hl,ht,hsmall,hω,hε,hmargin,he,hd,hfreq,hδ⟩
  obtain ⟨_,hq',_,_⟩ := hdy.estimates hs hp
  apply hi _ _ _ _ _ hdy hdef _ hclose hfix (hend.replace hsol.2.2.1)
  have hv : 0 ≤ energyCap a H μ + 1 := add_nonneg (cap_nonneg hs.apos hμ hH) zero_le_one
  refine trial (b := box) hw c.fits rfl t hJ hL hv hP hq' hin ?_ (hm.model hs.toSchedule hC)
  intro e i
  obtain ⟨h₁,h₂⟩ := heq.valid_reading hl ht hs.toSchedule hω hε hmargin (c.stamp_le e i)
  exact hx.shift (t := t) hw hq hshift heq.agrees (fun _ _ => rfl)
    (fun _ _ => rfl) (C := energyCap a H μ) (fun _ => le_rfl) e i h₁ h₂

end Kirchhoff.Unified.Stage.Bootstrap
