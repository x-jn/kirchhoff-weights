module

public import Damping.FrictionLift
public import Damping.FrictionDirichlet
public import Damping.UniquenessKernel

@[expose] public section

/-!
# Reconstructing a finite strong trajectory with constant friction

The assumed scalar equation is the physical-time equation. The rapidly
decreasing data estimates will be supplied by time scaling the normalized
solution. The conclusion identifies the same displacement and velocity
in the countable representation and the vector equation.
-/

noncomputable section
open MeasureTheory Set Kirchhoff.Dirichlet
open Damping.Local

namespace Damping.Friction

variable {ε T : ℝ} {u₀ v₀ : ℕ → ℝ} {u v : ℝ → ℕ → ℝ}
  {U V W D B A : ℝ → StringSpace}

theorem Physical.zero (h : Physical ε (Ico 0 T) u₀ v₀ u v) :
    ∀ t ∈ Ico 0 T, u t 0 = 0 ∧ v t 0 = 0 := by
  have hp := Measure.ae_count_iff.mp (h.2.2.kernel ordConnected_Ico) 0
  intro t ht
  simpa only [h.1,h.2.1, smul_zero, add_zero] using
    hp (by simp [freq]) t ht ht.1

theorem Physical.toStrong (he : 0 < ε) (h : Physical ε (Ico 0 T) u₀ v₀ u v)
    (hU : ∀ t ∈ Ico 0 T, ⇑(sineCoord (U t)) = u t)
    (hV : ∀ t ∈ Ico 0 T, ⇑(sineCoord (V t)) = v t)
    (hg : ∀ t ∈ Ico 0 T, Damping.Friction.Diagonal sineCoord (U t) (V t) (D t) (B t) (A t))
    (hcV : ContinuousOn V (Ico 0 T)) (hcW : ContinuousOn W (Ico 0 T))
    (hcB : ContinuousOn B (Ico 0 T)) (hcA : ContinuousOn A (Ico 0 T))
    (heq : ∀ t ∈ Ico 0 T, ε • W t + V t + (1 + ‖D t‖ ^ 2) • A t = 0) :
    Strong sineCoord ε (Ico 0 T) u₀ v₀ U V W D B A := by
  have h₀ := h.2.2.start
  have hu (t : ℝ) (ht : t ∈ Ico 0 T) (n : ℕ) :
      Kirchhoff.sineBasis.repr (U t) n = u t (n+1) := congrFun (hU t ht) (n+1)
  have hv (t : ℝ) (ht : t ∈ Ico 0 T) (n : ℕ) :
      Kirchhoff.sineBasis.repr (V t) n = v t (n+1) := congrFun (hV t ht) (n+1)
  have hd (t : ℝ) (ht : t ∈ Ico 0 T) (n : ℕ) :
      Kirchhoff.sineBasis.repr (D t) n = ((n+1 : ℕ) : ℝ) * u t (n+1) := by
    simpa only [sineCoord_succ, hu t ht] using (hg t ht).sqrtU (n+1)
  have hb (t : ℝ) (ht : t ∈ Ico 0 T) (n : ℕ) :
      Kirchhoff.sineBasis.repr (B t) n = ((n+1 : ℕ) : ℝ) * v t (n+1) := by
    simpa only [sineCoord_succ, hv t ht] using (hg t ht).sqrtV (n+1)
  have hw (t : ℝ) (ht : t ∈ Ico 0 T) (n : ℕ) :
      ε * Kirchhoff.sineBasis.repr (W t) n + v t (n+1) +
        (1 + strain Measure.count freq (u t)) * ((n+1 : ℕ) : ℝ)^2 * u t (n+1) = 0 := by
    have hstrain := (hg t ht).strain_eq
    rw [hU t ht] at hstrain
    have ha := (hg t ht).fullU (n+1)
    rw [sineCoord_succ, sineCoord_succ, hu t ht n] at ha
    have heq' := congrArg (fun x => Kirchhoff.sineBasis.repr x n) (heq t ht)
    simp only [map_add, map_smul, map_zero, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_zero,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hv t ht, ha] at heq'
    rw [hstrain, mul_assoc (1 + _)]
    exact heq'
  refine ⟨h₀, ⟨h.1, h.2.1⟩, (hU 0 h₀).trans ?_, (hV 0 h₀).trans ?_, hg,
    ?_, ?_, ?_,
    hcW, hcB, hcA, heq⟩
  · exact funext fun n => (physical_modes he h n).1
  · exact funext fun n => (physical_modes he h n).2.1
  · intro t₀ ht₀
    refine strong_derivative hcV ?_ ht₀
    intro t ht n
    rw [hv t ht n]
    exact ((physical_modes he h (n+1)).2.2 t ht).1.congr
      (fun s hs => hu s hs n) (hu t ht n)
  · intro t₀ ht₀
    refine strong_derivative hcW ?_ ht₀
    intro t ht n
    obtain ⟨z,hz,hz'⟩ := ((physical_modes he h (n+1)).2.2 t ht).2
    have hzEq : Kirchhoff.sineBasis.repr (W t) n = z := by
      apply mul_left_cancel₀ he.ne'
      linarith only [hw t ht n, hz']
    rw [hzEq]
    exact hz.congr (fun s hs => hv s hs n) (hv t ht n)
  · intro t₀ ht₀
    refine strong_derivative hcB ?_ ht₀
    intro t ht n
    rw [hb t ht n]
    exact (((physical_modes he h (n+1)).2.2 t ht).1.const_mul _).congr
      (fun s hs => hd s hs n) (hd t ht n)

end Damping.Friction
