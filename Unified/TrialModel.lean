module

public import Unified.TrialBridge
public import Unified.BootstrapPrefix
public import Unified.BootstrapRoles

@[expose] public section

/-! # The moving reference and the old portion of the forecast -/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Weights.Inverse Bootstrap
open Cascade.Directions (Pair)
open Cascade.UniformInverse (first last)
open Forecast (Parameter)
open Real

variable {σ : Type} {p M W : ℕ} [NeZero p] (c : Clock σ p (M+1))
    {a R α μ A J E L D : ℝ} {V : ℕ → ℝ} {K : ℕ}
    (g : Forecast.Start) (X : Label → ℕ → Pair)
    (φ : ∀ e : Fin (M+1), ℤ → Parameter → c.Axis e → Pair)

def before : Clock σ p M := ⟨c.tag,c.short,c.long,c.out⟩

abbrev kindAt (e : Fin (M+1)) := atIndex p c.tag e.val

def refValues : Reference c.m S Parameter :=
  fun e i => φ e i.val

/-- The parameter on the new edge follows the model trajectory
at every node, with the elapsed index measured from its first node. -/
def spliceParam (oldQ : Parameters c.before.m Parameter) : Parameters c.m Parameter :=
  fun e i => if he : e.val < M then oldQ ⟨e.val,he⟩ i else
    g.param (c.out M) (c.stamp e i - c.center M)

theorem prefix_old (e : Fin M) :
    g.centerY c (c.prefixValues X) φ e.castSucc =
    c.prefixValues X e.castSucc := by
  funext i
  exact g.centerY_old c _ φ e.isLt i

variable (oldQ : Parameters c.before.m Parameter)

theorem param_before (e : Fin M) (i : c.before.Time e) :
    c.spliceParam g oldQ e.castSucc i = oldQ e i := by
  unfold spliceParam
  exact dite_eq_left (show e.castSucc.val < M from e.isLt)

theorem model_eq_last :
    g.centerY c (c.prefixValues X) φ (Fin.last M) =
      evaluate (c.refValues φ) (c.spliceParam g oldQ) (Fin.last M) := by
  funext i
  simp only [Forecast.Start.centerY, Fin.val_last, lt_self_iff_false, ↓reduceIte,
    evaluate,refValues,spliceParam,dite_false]

theorem prior_joined :
    Joined (prior c.kindAt c.short c.long c.out) I
      (old (kind := c.kindAt) (S₀ := c.short) (H₀ := c.long) (p := c.out)
        (g.centerY c (c.prefixValues X) φ)) := by
  intro e f h
  simp only [old,c.prefix_old]
  exact c.prefix_joined X e.castSucc f.castSucc h

/-- Only the parameter and active error of the old physical path are
needed here. Its coordinates carry neither the new loss nor the new
clock shift. -/
def follows (a R α D : ℝ) (V : ℕ → ℝ) : Prop :=
  NodeBound c.before.m I α (pureWeight c.before.m a R V c.short c.long c.out)
    (fun e i j => c.prefixValues X e.castSucc i j - φ e.castSucc i.val (oldQ e i) j) D

theorem forecast_prefix (h : c.follows X φ oldQ a R α D V) :
    Prefix (kind := c.kindAt) (S₀ := c.short) (H₀ := c.long) (p := c.out)
      I a R α D V (g.centerY c (c.prefixValues X) φ) (c.refValues φ)
      (c.spliceParam g oldQ) := by
  refine ⟨?_,c.model_eq_last g X φ oldQ⟩
  intro e i j
  change ‖g.centerY c (c.prefixValues X) φ e.castSucc i j -
    φ e.castSucc i.val (c.spliceParam g oldQ e.castSucc i) j‖ ≤ _
  rw [c.prefix_old]
  exact (congrArg (fun q' => ‖c.prefixValues X e.castSucc i j - φ e.castSucc i.val q' j‖)
    (c.param_before g oldQ e i)).le.trans (h e i j)

theorem forecast_exterior {Q : Set Parameter} {F : ℝ}
    (h : c.follows X φ oldQ a R α D V)
    (hs : Schedule a R V c.short c.long) (hD : 0 ≤ D)
    (hsmall : total a R V c.long * D ≤ 1)
    (he : ExternalSize (c.refValues φ) I α (F-1) Q)
    (hq : ∀ e i, c.spliceParam g oldQ e i ∈ Q) (b : c.Slot) :
    ‖b.active (g.centerY c (c.prefixValues X) φ)‖ ≤ F*b.factor α := by
  have hy := (c.forecast_prefix g X φ oldQ h).model hs hD
  refine he.actual hy ?_ hq b.time b.external
  intro e i
  exact (mul_le_mul_of_nonneg_right (hs.err_le _) hD).trans hsmall

end Kirchhoff.Unified.Stage.Restore.Clock
