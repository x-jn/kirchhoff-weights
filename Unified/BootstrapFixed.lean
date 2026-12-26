module

public import Unified.BootstrapUniform

@[expose] public section

/-!
# Step 6 for the simultaneous solution

The old model may be discontinuous at the junction. The comparison
on each reading uses that reading's own reference. At the two global
ends only the internal coordinates of the trial center are relevant.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Weights.Inverse Cascade.UniformInverse
open Cascade.Trial.Active (Periods)
open Cascade.Directions (Op)
open Kirchhoff.Unified.Stage.Passive (Slot)
open Damping.Waits

variable {K : Type} {S : K → Type} [∀ k, Fintype (S k)] {M N W : ℕ}
    {I : ∀ k, S k} {A : ∀ k, ℤ → Operator (S k)} {F G : Periods S}
    {a R α μ H B L V c D κ Z V₀ : ℝ} {U S₀ H₀ : ℕ → ℝ} {p : ℕ → ℕ}
    {Q : Set (ℝ × ℝ)} {q₀ : ℝ × ℝ}

def SameEnds {m : Layout K (Fin M)} (I : ∀ k, S k) (X X' : m.States S) : Prop :=
  (∀ e : Fin M, e.val = 0 → X e (first _ _) (I _) = X' e (first _ _) (I _)) ∧
  (∀ e : Fin M, M ≤ e.val+1 → X e (last _ _) (I _) = X' e (last _ _) (I _))

omit [∀ k, Fintype (S k)] in
theorem SameEnds.replace {m : Layout K (Fin M)} {X X' Y : m.States S}
    {T : Bands m S} (he : SameEnds I X X') (hon : OnLines m I F G T X Y) :
    OnLines m I F G T X' Y := by
  refine ⟨hon.right,hon.left,?_,?_⟩
  · intro e h
    simpa only [Pi.sub_apply,he.2 e h] using hon.final e h
  · intro e h
    simpa only [Pi.sub_apply,he.1 e h] using hon.initial e h

variable {m : Layout K (Fin (M+1))} {b : SwitchBox m I N}
    {T : b.box → Bands m S} {X O : b.box → m.States S}
    {Uop : b.box → Slot m I → ℕ → Op} {d : b.box → Slot m I → ℕ → ℝ}
    {loss : b.box → ℕ → ℝ} {t : b.box}
    {P : Reference m S (ℝ × ℝ)} {q qhat : Parameters m (ℝ × ℝ)}

theorem recover
    (h : Ready a R b.α U S₀ H₀ W)
    (hm : Weights.StageWeight.Fits m (edgeSteps S₀ H₀ p))
    (hw : b.w = fun e i => weight a R b.α U S₀ H₀ p W M (node m e i))
    (hd : 0 ≤ b.radius) (hL : 0 ≤ L) (hV : 0 ≤ V₀)
    (hmodel : NodeBound m I b.α (pureWeight m a R U S₀ H₀ p)
      (b.Y₀ - evaluate P qhat) c)
    (hq : ∀ e i, qhat e i ∈ Q)
    (hshift : ∀ e i, dist (qhat e i) (q e i) ≤ b.w e i.val * V₀)
    (hsolution : b.Solves F G O X T Uop d loss t)
    (hend : SameEnds I (X t) (evaluate P q))
    (htight : Tightens m I A F G (pureWeight m a R U S₀ H₀ p)
      b.α μ H B L V Z (enlarged c b.radius (L*V₀)) κ c q₀)
    (hlocal : NodeBound m I b.α (pureWeight m a R U S₀ H₀ p)
      (t.val.1-evaluate P q) (enlarged c b.radius (L*V₀)) →
      Comparisons I A F G (pureWeight m a R U S₀ H₀ p)
        b.α μ H B L V Z (enlarged c b.radius (L*V₀)) κ Q q₀ P q (T t) t.val.1 (O t))
    (hreg : Regular P I b.α L Q) (hin : ∀ e i, q e i ∈ Q) :
    NodeBound m I b.α (pureWeight m a R U S₀ H₀ p) (t.val.1-evaluate P q) c := by
  have hbig := trial h hm hw t hd hL hV hreg hin hq hshift hmodel
  exact htight Q P q (T t) t.val.1 (O t) hsolution.1 hsolution.2.1
    (hend.replace hsolution.2.2.1) hbig (hlocal hbig)

end Kirchhoff.Unified.Stage.Bootstrap
