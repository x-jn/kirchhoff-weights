module

public import Unified.BootstrapEstimate
public import Unified.InverseExtension

@[expose] public section

/-!
# Recovery of the small radius at a fixed point

The parameter curve here takes values in the physical parameter plane.
The pure radius is used after the fixed point has been found.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Weights.Inverse Cascade.UniformInverse
open Cascade.MarkedFrames (Block)
open Cascade.Trial.Active (Periods)
open Cascade.Directions (Op)
open Kirchhoff.Unified.Stage.Passive (Slot)
open Damping.Waits
open scoped Classical

variable {K : Type} {S : K → Type} [∀ k, Fintype (S k)] {M W : ℕ}
    {I : ∀ k, S k} {A : ∀ k, ℤ → Operator (S k)} {F G : Periods S}
    {a R α μ H B L V C D κ Z : ℝ} {U S₀ H₀ : ℕ → ℝ} {p : ℕ → ℕ}
    {kind : Fin M → K} {Q : Set (ℝ × ℝ)} {q₀ : ℝ × ℝ}

/-- Local geometric and physical hypotheses on a path. None requires
a bound on the solution of a linear system. -/
structure Comparisons {m : Layout K (Fin M)} (I : ∀ k, S k)
    (A : ∀ k, ℤ → Operator (S k)) (F G : Periods S)
    (w : Fin M → ℤ → ℝ) (α μ H B L V Z D κ : ℝ)
    (Q : Set (ℝ × ℝ)) (q₀ : ℝ × ℝ)
    (P : Reference m S (ℝ × ℝ)) (q : Parameters m (ℝ × ℝ))
    (T : Bands m S) (Y O : m.States S) : Prop where
  close : BandsClose m F G T κ
  fixed : FixedEnds m I T
  marks : CommonMark P I μ L Q
  regular : Regular P I α L Q
  size : ExternalSize P I μ L Q
  inside : ∀ e i, q e i ∈ Q
  roles : ∃ ι : Type, RoleChange ι m I Y q Z
  drift : EdgeDrift q w V
  frozen : Frozen P I A q q₀ Y O α H B (threshold H D) w

theorem physical
    (h : Scale a R α μ L (jumpFactor Z H) D U S₀ H₀)
    (hp : Allowed S₀ H₀ W p)
    (hb : Bounds α H B L V (jumpFactor Z H)) (hC : 0 < C) (hD : tight C H B ≤ D)
    (hs : BandEstimate (layout kind S₀ H₀ p) I A F G a α κ C)
    (hl : ∀ k j, Block (F k j)) (hr : ∀ k j, Block (G k j))
    {P : Reference (layout kind S₀ H₀ p) S (ℝ × ℝ)}
    {q : Parameters (layout kind S₀ H₀ p) (ℝ × ℝ)} {T : Bands (layout kind S₀ H₀ p) S}
    {Y O : (layout kind S₀ H₀ p).States S}
    (ho : Orbit (layout kind S₀ H₀ p) O Y)
    (hj : Joined (layout kind S₀ H₀ p) I Y)
    (hon : OnLines (layout kind S₀ H₀ p) I F G T (evaluate P q) Y)
    (hdata : Comparisons I A F G (pureWeight (layout kind S₀ H₀ p) a R U S₀ H₀ p)
      α μ H B L V Z D κ Q q₀ P q T Y O)
    (hy : NodeBound (layout kind S₀ H₀ p) I α
      (pureWeight (layout kind S₀ H₀ p) a R U S₀ H₀ p) (Y-evaluate P q) D) :
    NodeBound (layout kind S₀ H₀ p) I α
      (pureWeight (layout kind S₀ H₀ p) a R U S₀ H₀ p) (Y-evaluate P q) (tight C H B) := by
  obtain ⟨ι,hroles⟩ := hdata.roles
  have hd := zero_le_one.trans ((one_le_tight hC hb.one hb.bound).trans hD)
  apply improve h hp hb hC hD hs hl hr hdata.close hdata.fixed ho hj hon
    hdata.marks hdata.regular hdata.size hdata.inside _ hdata.drift hdata.frozen hy
  apply hroles.drift (hdata.size.weaken hb.lipschitz hb.margin h.gap.le)
    hy (fun e i => h.control hd _ _) hdata.inside (zero_le_one.trans hb.one) h.rate.le
  intro e f hef
  change incoming S₀ H₀ (e.val+1) ≤ p f.val
  rw [← hef]
  exact (hp _).1

end Kirchhoff.Unified.Stage.Bootstrap
