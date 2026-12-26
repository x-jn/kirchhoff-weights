module

public import Kirchhoff.Slow.PassageSigns
public import Kirchhoff.Slow.TriplePaired
public import Kirchhoff.Slow.PairedLimits
public import Kirchhoff.Slow.TailCuts

@[expose] public section

/-!
# Full-period sampling on the two tails of a switch

The connecting solution converges on every fixed window after translation
by whole periods. Taking the finite sum over the doubled word gives
convergence of elapsed times to the physical periods at the two anchors.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain.Pattern.Paired

open Filter Topology Cascade Certificate.Symbolic TailCuts

variable {w : AllRows} {ε : ℝ} (D : Paired w ε) (j : Letter)

def grid : Grid where
  left := incoming w ε j
  right := outgoing w ε j
  l := 2 * pastHits j
  r := 2 * futureHits w ε j
  hl := Nat.mul_pos (by decide) (D.issuer_shadow j).pos
  hr := Nat.mul_pos (by decide) (D.receiver_shadow j).pos
  left_step k := by simp only [incoming, Nat.cast_mul, Nat.cast_ofNat]; ring
  right_step k := by simp only [outgoing, Nat.cast_mul, Nat.cast_ofNat]; ring


theorem issuer_elapsed :
    Tendsto (fun k => elapsed
      (fun n => SignedGerms.τ (ArcWord.side j) (offset j) ε (D.value j .connecting n))
      ((D.grid j).left k) (D.grid j).l) atBot
      (𝓝 (fullTime (before (dilation ε) j) (D.point j .issuer) (pastHits j))) := by
  rw [← D.issuer_duration j]
  unfold elapsed
  exact tendsto_finsetSum _ fun i _ =>
    (SignedGerms.duration_continuous (D.good j .issuer i)).tendsto.comp (D.issuer_window j i)

theorem receiver_elapsed :
    Tendsto (fun k => elapsed
      (fun n => SignedGerms.τ (ArcWord.side j) (offset j) ε (D.value j .connecting n))
      ((D.grid j).right k) (D.grid j).r) atTop
      (𝓝 (fullTime (after (dilation ε) j) (D.point j .receiver) (futureHits w ε j))) := by
  rw [← D.receiver_duration j]
  unfold elapsed
  exact tendsto_finsetSum _ fun i _ =>
    (SignedGerms.duration_continuous (D.good j .receiver i)).tendsto.comp (D.receiver_window j i)

end Kirchhoff.Slow.Chain.Pattern.Paired
