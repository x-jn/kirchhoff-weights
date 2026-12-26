module

public import Unified.BootstrapClock
public import Unified.BootstrapResult

@[expose] public section

/-!
# The physical form of the bootstrap

All nodes are observations of the same collection of physical arcs.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.UniformInverse Cascade.EdgeTypes Cascade.Factors
open Cascade.EdgeSampling (Cuts Points)
open Cascade.Trial.Active (Periods)
open Restore Weights.Inverse Metric

theorem CommonMark.weaken {K : Type} {M : ℕ} {S : K → Type} {m : Layout K (Fin M)}
    {I : ∀ k, S k} {E : Type} {Q : Set E} {P : Reference m S E} {μ α L : ℝ}
    (h : CommonMark P I μ L Q) (hL : 0 ≤ L) (hα : 0 ≤ α) (hle : α ≤ μ) :
    CommonMark P I α L Q := by
  intro e f hef x hx
  obtain ⟨b,hr,hl⟩ := h e f hef x hx
  exact ⟨b,hr.trans (mul_le_mul_of_nonneg_left
    (exp_le hα hle (Nat.cast_nonneg _) le_rfl) hL),hl.trans
    (mul_le_mul_of_nonneg_left (exp_le hα hle (Nat.cast_nonneg _) le_rfl) hL)⟩

variable {σ : Type} {p M W : ℕ} [NeZero p] {c : Clock σ p M}
    {a R α μ η β E f g A T B L κ D C : ℝ}
    {b : Values p} {cuts : Cuts p σ} {x : Points p σ}
    {ω δ : Label → ℝ} {ε : ℕ → ℝ} {z : c.Path} {r : Restore.Run}
    {U : ℕ → ℝ} {F G : Periods (S (p := p) (σ := σ))}

/-- The value comparison at the actual input. On a return it includes
the comparison of the external matrices, without dividing by inputs. -/
def Defect (c : Clock σ p M) (a R α β f g B : ℝ) (b : Values p)
    (cuts : Cuts p σ) (U : ℕ → ℝ) (ε : ℕ → ℝ) (z : c.Path) (r : Restore.Run) : Prop :=
  ∀ e (i i' : c.Time e), i'.val = i.val+1 →
    OutputComparison (Profile.weight α (Wiring.external I (c.m.kind e)) i.val)
      (z.1 e i) (c.activeOut r e i)
      ((cuts (c.m.kind e)).F (c.parameters β ε z e i,EdgeTypes.freq a f g b (c.m.kind e))
        i.val (z.1 e i))
      (radius a R U c.short c.long c.out (c.stamp e i) * B)

abbrev target (c : Clock σ p M) (β : ℝ) (ε : ℕ → ℝ) (z : c.Path)
    (P : Reference c.m S (ℝ × ℝ)) : c.State :=
  evaluate P (c.parameters β ε z)

abbrev bound (c : Clock σ p M) (a R α β : ℝ) (U : ℕ → ℝ) (ε : ℕ → ℝ)
    (z : c.Path) (P : Reference c.m S (ℝ × ℝ)) (C : ℝ) : Prop :=
  NodeBound c.m I α (pureWeight c.m a R U c.short c.long c.out)
    (z.1 - target c β ε z P) C

/-- The quantitative consequence of the actual stopped equations. -/
def Improves (c : Clock σ p M) (a R α β E f g A T B κ D C : ℝ) (b : Values p)
    (cuts : Cuts p σ) (F G : Periods (S (p := p) (σ := σ))) (U : ℕ → ℝ)
    (P : Reference c.m S (ℝ × ℝ)) : Prop :=
  ∀ ω δ ε z r, Dynamics c a R α β E A T U ω δ ε z r →
    Defect c a R α β f g B b cuts U ε z r →
    ∀ H : Bands c.m S, BandsClose c.m F G H κ → FixedEnds c.m I H →
    OnLines c.m I F G H (target c β ε z P) z.1 →
    bound c a R α β U ε z P D → bound c a R α β U ε z P C

variable {P : Reference c.m S (ℝ × ℝ)}

theorem reduces (hs : PhysicalScale a R (μ/4) β E A T η W U c.short c.long)
    (hp : Allowed c.short c.long W c.out)
    (hmark : CommonMark P I μ L (closedBall (β,E) η))
    (hreg : Regular P I (μ/4) L (closedBall (β,E) η))
    (hext : ExternalSize P I μ L (closedBall (β,E) η))
    (hstop : ∀ ε z r, (∀ e i, c.parameters β ε z e i ∈ closedBall (β,E) η) →
      Defect c a R (μ/4) β f g B b cuts U ε z r →
      Stops a β E f g b cuts x P (c.parameters β ε z) z.1 (c.activeOut r)
        (pureWeight c.m a R U c.short c.long c.out) (μ/4) B)
    (hi : ∀ q H Y O, Improvement Label a R β E f g μ L B (variation a β E A T)
      (costFactor a β E A T) (β+1) η κ D C b cuts x F G U c.short c.long c.out P q H Y O) :
    Improves c a R (μ/4) β E f g A T B κ D C b cuts F G U P := by
  intro ω δ ε z r hd hdef H hclose hfix hon hy
  obtain ⟨ho,hq,hrole,hdr⟩ := hd.estimates hs hp
  refine hi _ _ _ _ _ (Set.Subset.refl _) hmark hreg hext hclose hfix
    hd.equations.active hd.equations.agrees.1 hon ho ?_ hdr (hstop _ _ _ hq hdef) hy
  convert hrole using 1

end Kirchhoff.Unified.Stage.Bootstrap
