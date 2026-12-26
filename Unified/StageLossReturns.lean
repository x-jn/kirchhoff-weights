module

public import Unified.StageLossSampling
public import Damping.ArcsMotion

@[expose] public section

/-!
# The two kinds of comparison with the periodic orbit

On returns the input is an aligned pair, including the two nearby
zeros with the same gate. During the single flight the gate may
change. The latter case only uses boundedness of each arc separately.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Loss.New

open Damping.Arcs Cascade Finset Damping.Waits Real

variable {M : ℕ} {U T α e δ a R q : ℝ} {S : ℕ → ℝ} (b : New M)

structure Return (δ : ℝ) where
  t : ℝ
  H : ℝ
  τ : ℝ
  r : ℝ
  σ : ℝ
  m : ℝ
  i : Label
  η : Label → ℝ
  y : Label → ℝ → ℝ
  w : Label → ℝ → ℝ
  c : ℝ → ℝ
  mark : i ∈ activeAt M
  actual : Active (activeAt M) H t b.b.ρ b.b.d b.coeff b.x b.v
  reference : Active (activeAt M) H t η 0 c y w
  aligned : Aligned (activeAt M) t δ b.b.ρ b.b.d η 0 b.coeff c b.x b.v y w
  hit : Hit t τ r σ m (b.b.ρ i) (b.x i) (b.v i) b.D
  hit' : Hit t τ r σ m (η i) (y i) (w i) b.p.duration
  agree : ∀ u ∈ Set.Icc 0 b.p.duration, c u = b.p.coeff u
  speed : ∀ u ∈ Set.Icc 0 b.p.duration, ∀ j ∈ activeAt M, w j u = modelV b.b b.p b.s j u

theorem on_return (p : b.Return δ) (ht : activePair p.H p.t / p.m * δ ≤ e)
    (hp : activePair p.H p.t * δ ≤ e) (hc : activeCoeff p.H p.t * δ ≤ e)
    (ho : ∀ i ∈ b.b.old, ‖(b.x i 0,b.v i 0)-b.s.z i‖ ≤ e) : b.Difference e := by
  refine ⟨(p.aligned.stop p.actual p.reference p.mark p.hit p.hit').1.trans ht,?_,?_,ho⟩
  · intro t hu hv i hi
    rw [← p.speed t hv i hi]
    refine (magnitudes _ _).trans ?_
    exact (le_amp_snd _ _).trans
      ((p.aligned.pair p.actual p.reference hi (Set.Icc_subset_Icc_right p.hit.mem.2 hu)).trans hp)
  · intro t hu hv
    rw [← p.agree t hv]
    exact (p.aligned.coeff p.actual p.reference (Set.Icc_subset_Icc_right p.hit.mem.2 hu)).trans hc

theorem on_flight (h : b.Sampling U T α S) (hd : b.Rates a R q U)
    (ht : 2*T ≤ e) (hu : 2*U ≤ e)
    (ho : ∀ i ∈ b.b.old, ‖(b.x i 0,b.v i 0)-b.s.z i‖ ≤ e) : b.Difference e := by
  have he := b.speeds h hd
  have hU := (factor_nonneg h.control.pos.le b.H).trans h.factor_le
  refine ⟨?_,?_,?_,ho⟩
  · refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg he.duration.1,abs_of_nonneg he.period.1]
    exact (add_le_add he.duration.2 he.period.2).trans ((two_mul _).symm.trans_le ht)
  · intro t hs hq i hi
    refine (magnitudes _ _).trans ?_
    exact (abs_sub _ _).trans
      ((add_le_add (he.active t hs i hi) (b.active_bound hU he hq i hi)).trans
        ((two_mul _).symm.trans_le hu))
  · intro t hs hq
    exact (abs_sub _ _).trans
      ((add_le_add ((h.control.abs hs).trans h.period)
        ((b.regular.control.abs hq).trans h.period)).trans ((two_mul _).symm.trans_le ht))

end Kirchhoff.Unified.Stage.Loss.New
