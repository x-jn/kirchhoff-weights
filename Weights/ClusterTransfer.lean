module

public import Weights.ClusterEvolution
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Operator-valued transfers on finite histories

The evolution at each node is a bounded linear operator. The actual
deviation is the difference of two such products applied to one initial
pair. All estimates also apply when the centre carries no spectral mass.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set Real Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L : Kernel E} {n : ℕ} {X Y : Trace E} {z w : E}
  {a d : ℕ → ℝ} {ω σ : Param} {Λ b P Q : ℝ}

theorem Solves.add (hx : Solves n K ω z X) (hy : Solves n K ω w Y) :
    Solves n K ω (z+w) (X+Y) where
  cont i hi := (hx.cont i hi).add (hy.cont i hi)
  join i hi := by simp only [Pi.add_apply, hx.join i hi, hy.join i hi]
  init := by simp only [Pi.add_apply, hx.init, hy.init]
  ode i hi t ht := by
    simpa only [Pi.add_apply, map_add, smul_add] using
      (hx.ode i hi t ht).add (hy.ode i hi t ht)

theorem Solves.smul (hx : Solves n K ω z X) (r : ℝ) :
    Solves n K ω (r • z) (r • X) where
  cont i hi := (hx.cont i hi).const_smul r
  join i hi := by simp only [Pi.smul_apply, hx.join i hi]
  init := by simp only [Pi.smul_apply, hx.init]
  ode i hi t ht := by
    simpa only [Pi.smul_apply, map_smul] using
      (hx.ode i hi t ht).const_smul r

variable [CompleteSpace E]

theorem node_bound (hK : Regular K) (ha : Controls n K a)
    (hω : ‖ω‖ ≤ Λ) (hz : ‖z‖ ≤ P) :
    ‖node hK ω z n‖ ≤ P * exp (Λ * cost n a) := by
  simpa only [history_zero] using ((history_solves hK ω z n).bound ha hω hz).2

theorem deviation_bound (hK : Regular K) (ha : Controls n K a)
    (hω : ‖ω‖ ≤ Λ) (hσ : ‖σ‖ ≤ Λ) (hb : ‖ω-σ‖ ≤ b) (hz : ‖z‖ ≤ P) :
    ‖deviation hK ω σ z n‖ ≤ b * cost n a * P * exp (Λ * cost n a) ^ 2 := by
  simpa only [deviation, Pi.sub_apply, history_zero] using
    ((history_solves hK ω z n).frequency (history_solves hK σ z n) ha hω hσ hb hz).2

theorem node_sub_bound (hK : Regular K) (hL : Regular L)
    (ha : Controls n K a) (ha' : Controls n L a) (hd : Controls n (K-L) d)
    (hσ : ‖σ‖ ≤ Λ) (hw : ‖w‖ ≤ P) (hz : ‖z-w‖ ≤ Q) :
    ‖node hK σ z n - node hL σ w n‖ ≤
      (Q + Λ * cost n d * (P * exp (Λ * cost n a))) * exp (Λ * cost n a) := by
  simpa only [Pi.sub_apply, history_zero] using
    ((history_solves hK σ z n).coefficient (history_solves hL σ w n) ha ha' hd hσ hw hz).2

theorem deviation_sub_bound (hK : Regular K) (hL : Regular L)
    (ha : Controls n K a) (ha' : Controls n L a) (hd : Controls n (K-L) d)
    (hω : ‖ω‖ ≤ Λ) (hσ : ‖σ‖ ≤ Λ) (hb : ‖ω-σ‖ ≤ b)
    (hw : ‖w‖ ≤ P) (hz : ‖z-w‖ ≤ Q) :
    ‖deviation hK ω σ z n - deviation hL ω σ w n‖ ≤
      b * (cost n a * Q + P * cost n d) * exp (5 * (Λ * cost n a)) := by
  simpa only [deviation, Pi.sub_apply, history_zero] using
    ((history_solves hK ω z n).mixed (history_solves hK σ z n)
      (history_solves hL ω w n) (history_solves hL σ w n) ha ha' hd hω hσ hb hw hz).2

def linearTransfer (hK : Regular K) (ω : Param) (n : ℕ) : E →ₗ[ℝ] E where
  toFun z := node hK ω z n
  map_add' x y := by
    have h := ((history_solves hK ω (x+y) n).unique
      ((history_solves hK ω x n).add (history_solves hK ω y n)) hK).2
    simpa only [Pi.add_apply, history_zero] using h
  map_smul' r x := by
    have h := ((history_solves hK ω (r • x) n).unique
      ((history_solves hK ω x n).smul r) hK).2
    simpa only [Pi.smul_apply, history_zero, RingHom.id_apply] using h

/-- The chronological transfer up to a node. -/
def transfer (hK : Regular K) (ω : Param) (n : ℕ) : E →L[ℝ] E where
  toLinearMap := linearTransfer hK ω n
  cont := by
    obtain ⟨a, ha⟩ := hK.exists_controls
    have hbound : ∀ x, ‖linearTransfer hK ω n x‖ ≤ exp (‖ω‖ * cost n a) * ‖x‖ := by
      intro x
      rw [mul_comm]
      exact node_bound hK (ha n) le_rfl le_rfl
    exact ((linearTransfer hK ω n).mkContinuous _ hbound).continuous

theorem transfer_apply (hK : Regular K) (ω : Param) (n : ℕ) (z : E) :
    transfer hK ω n z = node hK ω z n := rfl

theorem transfer_zero (hK : Regular K) (ω : Param) :
    transfer hK ω 0 = ContinuousLinearMap.id ℝ E := by
  apply ContinuousLinearMap.ext
  intro z
  rw [transfer_apply, node]
  rfl

/-- The single-arc factor, using a constant sequence of this arc. -/
def step (hK : Regular K) (ω : Param) (i : ℕ) : E →L[ℝ] E :=
  transfer (K := fun _ => K i) (fun _ => hK i) ω 1

theorem transfer_succ (hK : Regular K) (ω : Param) (i : ℕ) :
    transfer hK ω (i+1) = (step hK ω i).comp (transfer hK ω i) := by
  apply ContinuousLinearMap.ext
  intro z
  rfl

/-- Equation hist. Both factors are actual solution operators for the
same coefficient along the path. -/
theorem hist (hK : Regular K) (ω σ : Param) (z : E) (n : ℕ) :
    deviation hK ω σ z n = (transfer hK ω n - transfer hK σ n) z := rfl

/-- The four estimates of equation Tomega on a concatenation of arcs. -/
theorem transfer_bound (hK : Regular K) (ha : Controls n K a)
    (hω : ‖ω‖ ≤ Λ) :
    ‖transfer hK ω n‖ ≤ exp (Λ * cost n a) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (exp_pos _).le
  intro x
  rw [mul_comm]
  exact node_bound hK ha hω le_rfl

theorem transfer_frequency (hK : Regular K) (ha : Controls n K a)
    (hω : ‖ω‖ ≤ Λ) (hσ : ‖σ‖ ≤ Λ) (hb : ‖ω-σ‖ ≤ b) :
    ‖transfer hK ω n - transfer hK σ n‖ ≤
      b * cost n a * exp (Λ * cost n a) ^ 2 := by
  have hb' := (norm_nonneg (ω-σ)).trans hb
  have ha' := ha.cost_nonneg
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [← hist]
  exact (deviation_bound hK ha hω hσ hb (z := x) le_rfl).trans (le_of_eq (by ring))

theorem transfer_coefficient (hK : Regular K) (hL : Regular L)
    (ha : Controls n K a) (ha' : Controls n L a) (hd : Controls n (K-L) d)
    (hω : ‖ω‖ ≤ Λ) :
    ‖transfer hK ω n - transfer hL ω n‖ ≤
      Λ * cost n d * exp (Λ * cost n a) ^ 2 := by
  have hΛ := (norm_nonneg ω).trans hω
  have hd' := hd.cost_nonneg
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have h0 : ‖x - x‖ ≤ 0 := by simp
  change ‖node hK ω x n - node hL ω x n‖ ≤ _
  exact (node_sub_bound hK hL ha ha' hd hω le_rfl h0).trans (le_of_eq (by ring))

theorem transfer_mixed (hK : Regular K) (hL : Regular L)
    (ha : Controls n K a) (ha' : Controls n L a) (hd : Controls n (K-L) d)
    (hω : ‖ω‖ ≤ Λ) (hσ : ‖σ‖ ≤ Λ) (hb : ‖ω-σ‖ ≤ b) :
    ‖(transfer hK ω n - transfer hK σ n) - (transfer hL ω n - transfer hL σ n)‖ ≤
      b * cost n d * exp (5 * (Λ * cost n a)) := by
  have hb' := (norm_nonneg (ω-σ)).trans hb
  have hd' := hd.cost_nonneg
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have h0 : ‖x - x‖ ≤ 0 := by simp
  change ‖deviation hK ω σ x n - deviation hL ω σ x n‖ ≤ _
  exact (deviation_sub_bound hK hL ha ha' hd hω hσ hb le_rfl h0).trans (le_of_eq (by ring))

/-- Evaluation at the centre is legitimate even off the support of the
chosen spectral measure. -/
theorem continuous_transfer (hK : Regular K) (n : ℕ) :
    Continuous (fun ω => transfer hK ω n) := by
  obtain ⟨a, ha⟩ := hK.exists_controls
  have hna := (ha n).cost_nonneg
  rw [continuous_iff_continuousAt]
  intro u
  have hbu (v : Param) (hv : v ∈ closedBall u 1) : ‖v‖ ≤ ‖u‖ + 1 := by
    have hle := norm_le_norm_sub_add v u
    rw [mem_closedBall, dist_eq_norm] at hv
    linarith
  let B := cost n a * exp ((‖u‖ + 1) * cost n a) ^ 2
  have hB : 0 ≤ B := by unfold B; positivity
  have hlip : LipschitzOnWith ⟨B, hB⟩ (fun ω => transfer hK ω n) (closedBall u 1) := by
    refine lipschitzOnWith_iff_norm_sub_le.mpr ?_
    intro x hx y hy
    change ‖transfer hK x n - transfer hK y n‖ ≤ B * ‖x-y‖
    exact (transfer_frequency hK (ha n) (hbu x hx) (hbu y hy) le_rfl).trans
      (le_of_eq (by unfold B; ring))
  exact hlip.continuousOn.continuousAt (closedBall_mem_nhds u zero_lt_one)

theorem continuous_deviation (hK : Regular K) (σ : Param) (z : E) (n : ℕ) :
    Continuous (fun ω => deviation hK ω σ z n) := by
  simp only [hist]
  exact ((continuous_transfer hK n).sub continuous_const).clm_apply continuous_const

end Kirchhoff.Weights.Cluster
