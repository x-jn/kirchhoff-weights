module

public import Weights.FactorsTransport

@[expose] public section

/-!
# Uniform operator estimates on a varying family of cuts

The two-point bounds involve the entire active parameter vector and
the passive rate. Both tails approach their own period with a common
geometric ratio, while the middle flight uses the original time order.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Modal Modal.Mark ParameterBounds Metric Set BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
    {b : Cut r k} {p : Cut.Base ι} {ρ d A C μ K M ν : ℝ}
    {x : Cut.Base ι → ℤ →ᵇ Coords r} {l u : Cut.Base ι → Coords r}

def matrixStep (b : Cut r k) (x : Cut.Base ι → ℤ →ᵇ Coords r) (n : ℤ) :=
  nativeMatrix b (Cut.tag n) (fun q => x q n)

structure StepBounds (b : Cut r k) (x : Cut.Base ι → ℤ →ᵇ Coords r)
    (l u : Cut.Base ι → Coords r) (p : Cut.Base ι) (ρ R B τ : ℝ) : Prop where
  first : OnBall (nativeMatrix b 0 l) (p,ρ) R B
  last : OnBall (nativeMatrix b 2 u) (p,ρ) R B
  steps : ∀ n, OnBall (matrixStep b x n) (p,ρ) R B
  past : ∀ w ∈ closedBall (p,ρ) R, ∀ n : ℕ,
    ‖matrixStep b x (-((n+1 : ℕ):ℤ)) w - nativeMatrix b 0 l w‖ ≤ B * τ^n
  future : ∀ w ∈ closedBall (p,ρ) R, ∀ n : ℕ,
    ‖matrixStep b x ((n:ℤ)+1) w - nativeMatrix b 2 u w‖ ≤ B * τ^n

private theorem exp_bound {n m : ℕ} (hμ : 0 < μ) (hm : n ≤ m) :
    Real.exp (-μ * m) ≤ Real.exp (-μ)^n := by
  rw [← Real.exp_natCast_mul,mul_comm (n:ℝ)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by exact_mod_cast hm) (by linarith))

theorem varied_steps (hc : b.Continued ν C K p (x p) (l p) (u p)) (ρ : ℝ)
    (hd : 0 < d) (hA : 1 ≤ A) (hμ : 0 < μ)
    (hx : OnBall x p d A) (hl : OnBall l p d A) (hu : OnBall u p d A)
    (hg : ∀ q ∈ closedBall p d, Cut.Geometric μ A (x q) (l q) (u q)) :
    ∃ R B : ℝ, 0 < R ∧ 0 < B ∧ StepBounds b x l u p ρ R B (Real.exp (-μ)) := by
  obtain ⟨D,B,hD,hB,hs⟩ := sample_bounds hc ρ
  have ha := zero_lt_one.trans_le hA
  let R := min d (D/A)
  have hr : 0 < R := lt_min hd (div_pos hD ha)
  have hrd : R ≤ d := min_le_left _ _
  have hrs : A * R ≤ D := by rw [mul_comm]; exact (le_div_iff₀ ha).mp (min_le_right _ _)
  have hL := nativeMatrix_change hA hl hr hrd hrs hB (hs 0).2 (sample_left hc ρ)
  have hU := nativeMatrix_change hA hu hr hrd hrs hB (hs 2).2 (sample_right hc ρ)
  have hX (n : ℤ) : OnBall (fun q => x q n) p d A := fun q hq t ht =>
    (norm_coe_le_norm (x q - x t) n).trans (hx q hq t ht)
  have ht (n : ℤ) := nativeMatrix_change hA (hX n) hr hrd hrs hB
    (hs (Cut.tag n)).2 (sample_visit b p (x p) (l p) (u p) ρ n)
  refine ⟨R,B*A,hr,mul_pos hB ha,hL.2,hU.2,fun n => (ht n).2,?_,?_⟩
  · intro w hw n
    have hi : Cut.tag (-((n+1 : ℕ):ℤ)) = 0 := Cut.tag_left (by omega)
    have hm := (ht (-((n+1 : ℕ):ℤ))).1 w hw
    rw [hi] at hm
    rw [matrixStep,hi,mul_assoc]
    refine nativeMatrix_tails hB (hs 0).2 hm (hL.1 w hw) ?_
    exact ((hg _ (base_mem hw hrd)).past (n+1)).trans
      (mul_le_mul_of_nonneg_left (exp_bound hμ (Nat.le_succ _)) ha.le)
  · intro w hw n
    have hi : Cut.tag ((n:ℤ)+1) = 2 := Cut.tag_right (by omega)
    have hm := (ht ((n:ℤ)+1)).1 w hw
    rw [hi] at hm
    rw [matrixStep,hi,mul_assoc]
    refine nativeMatrix_tails hB (hs 2).2 hm (hU.1 w hw) ?_
    exact ((hg _ (base_mem hw hrd)).future n).trans
      (mul_le_mul_of_nonneg_left (exp_bound hμ le_rfl) ha.le)

end Kirchhoff.Weights.Coupled
