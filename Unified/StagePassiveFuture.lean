module

public import Unified.StagePassivePast

@[expose] public section

/-!
# Two bounds on a passive future

For an old label the same truncated vector is used at every node of
the output. On the appended edge the model is propagated by different
matrices. The common prefix only has to satisfy the old equations
through the last old middle.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Passive

open Cascade.Directions Cascade.Products Damping.Waits Real Finset
open Weights.Phase (travel ProductBound)

variable {q : Constants} {a R α μ β γ : ℝ} {V S H : ℕ → ℝ} {p : ℕ → ℕ}
    {K W M l s t j N n : ℕ} {T : ℕ → Op} {D g : ℕ → ℝ} {v : Plane}
    {y y₀ : Pair} {x : ℕ → Plane}

/-- Restrict the input to the common prefix. The outer node t is
unchanged. In applications it lies in the prefix. -/
theorem FutureData.restrict {B c L : ℝ} (ht : FutureData T D g v s t N B c α L)
    (hn : n ≤ N) : FutureData T D g v s t n B c α L :=
  ⟨ht.det, fun i hi => ht.dur i
    (mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans_le hn⟩),
    ht.growth,ht.band,ht.pull,ht.far.interval le_rfl hn⟩

/-- The old physical future solves the damped equation with the model
durations. The only estimates involving both sets of matrices are
one-step estimates, with a time factor after the band. -/
def FutureComparison (q : Constants) (a R α β γ : ℝ) (V S H : ℕ → ℝ) (p : ℕ → ℕ)
    (K M l s t : ℕ) (T : ℕ → Op) (D : ℕ → ℝ) (v : Plane) (y₀ : Pair) (x : ℕ → Plane) : Prop :=
  let n := middle S H p M
  t ≤ middle S H p (4*(l+K+1)) ∧
  ∃ (U : ℕ → Op) (D' h Δ : ℕ → ℝ),
    FutureData U D' h v s t n q.B q.c α (S l) ∧
    asPair.symm y₀ ∈ line (adjugate (travel U s t)) v ∧ x s = asPair.symm y₀ ∧
    (∀ i ∈ Ico s n, x (i+1) = physical U (exponent a R β γ S H p D') i (x i)) ∧
    (∀ i, 0 ≤ Δ i) ∧
    (∀ i ∈ Ico s n, Δ i ≤ q.F * weight a R α V S H p K M i) ∧
    (∀ i ∈ Ico s n, |D i-D' i| ≤ q.C * Δ i) ∧
    (∀ i, s ≤ i → i < t → ‖T i-U i‖ ≤ q.C * Δ i) ∧
    ∀ i, t ≤ i → i < n → ‖T i-U i‖ ≤ q.C * Damping.Waits.freq R a l * (radius a R V S H p i * Δ i)

/-- Appended model transfers and the one-step comparison with them.
The new edge is the only place where the loss envelope is required. -/
def NewComparison (q : Constants) (a R α μ : ℝ) (V S H : ℕ → ℝ) (p : ℕ → ℕ)
    (K M l N : ℕ) (T : ℕ → Op) (d : ℕ → ℝ) (x : ℕ → Plane) : Prop :=
  let J := Ico (middle S H p M) N
  ∃ (U : ℕ → Op) (c : ℕ), (∀ i ∈ J, x (i+1) = U i (x i)) ∧
    (∀ i ∈ J, ‖x i‖ ≤ q.P * cutoff α S l ^ 3) ∧
    ∀ i ∈ J, ‖physical T d i - U i‖ ≤ q.L * Damping.Waits.freq R a l * err V R a (M/4) *
      envelope q.envelopeA q.envelopeB μ c (weight a R α V S H p K M) i

theorem Uniform.future_before (u : Uniform q a R α μ V S H K W)
    (r : LabelClock a R α β γ V S H p K W l q.d)
    (ht : FutureData T D g v s t N q.B q.c α (S l)) (hst : s ≤ t)
    (hn : middle S H p M ≤ N) (hv : ‖v‖ = 1) (hy : ‖y‖ ≤ (q.E+1) * cutoff α S l^4)
    (hl : l+K+3 ≤ M/4)
    (hold : FutureComparison q a R α β γ V S H p K M l s t T D v y₀ x)
    (hj : s ≤ j) (hj' : j ≤ middle S H p M)
    (hc : ‖y-y₀‖ ≤ 2*q.J*cutoff α S l^4 * weight a R α V S H p K M j) :
    ‖update T (exponent a R β γ S H p D) s (adjugate (travel T s t)) v y j - x j‖ ≤
      cutoff α S l ^ 2 * weight a R α V S H p K M j := by
  obtain ⟨hprev,U,D',h,Δ,hu,hline,hend,hsteps,hΔ,hδ,hD,hnear,hfar⟩ := hold
  have htn := hprev.trans (middle_mono S H p (by omega : 4*(l+K+1) ≤ M))
  have hdet : (adjugate (travel U s t)).det = 1 :=
    (det_adjugate _).trans (segment_det_one hu.det s (t-s))
  have hrec := recover (s := j) hu.det hdet hv hline hend
    (d := exponent a R β γ S H p D') (fun i hi hi' => hsteps i (mem_Ico.mpr (by omega)))
  rw [hrec]
  exact (ht.restrict hn).old_update hu r (u.displacement l) (u.small l)
    u.future hv hl hprev q.hF hΔ hδ hD hnear hfar hst htn hj hj'
    (middle_mono S H p (Nat.le_succ M)) hy hc

theorem Uniform.future_bounds (u : Uniform q a R α μ V S H K W)
    (r : LabelClock a R α β γ V S H p K W l q.d)
    (ht : FutureData T D g v s t N q.B q.c α (S l)) (hst : s ≤ t)
    (hn : middle S H p M ≤ N) (hN : N ≤ middle S H p (M+1))
    (hj : s ≤ j) (hj' : j ≤ N) (hv : ‖v‖ = 1) (hy : ‖y‖ ≤ (q.E+1) * cutoff α S l^4)
    (hmodel : ‖asPair (x j)‖ ≤ cutoff α S l)
    (hold : l+K+3 ≤ M/4 → FutureComparison q a R α β γ V S H p K M l s t T D v y₀ x)
    (hnew : l+K+3 ≤ M/4 → NewComparison q a R α μ V S H p K M l N T
      (exponent a R β γ S H p D) x)
    (hc : l+K+3 ≤ M/4 → s ≤ middle S H p (4*(l+K+1)) → ∀ i,
      ‖y-y₀‖ ≤ 2*q.J*cutoff α S l^4 * weight a R α V S H p K M i) :
    PairBounds (update T (exponent a R β γ S H p D) s (adjugate (travel T s t)) v y j)
      (x j) (cutoff α S l) (weight a R α V S H p K M j) := by
  have hz := ht.bound r (u.displacement l) u.future hst hj hj'
  refine u.pair ((u.small l).future_size hv hy hz) hmodel ?_
  intro hl
  have ht' := (hold hl).1
  have hs' := hst.trans ht'
  have htm := ht'.trans (middle_mono S H p (by omega : 4*(l+K+1) ≤ M))
  have hbefore (i : ℕ) (hi : s ≤ i) (him : i ≤ middle S H p M) :=
    u.future_before r ht hst hn hv hy hl (hold hl) hi him (hc hl hs' i)
  rcases le_total j (middle S H p M) with h|h
  · have he := cutoff_le_one u.damping.toReady.toSchedule r.ready.alpha l
    have hε := cutoff_pos α S l
    have he' : cutoff α S l ^ 2 ≤ √(cutoff α S l) := by
      rw [sq]
      exact (mul_le_of_le_one_right hε.le he).trans (self_le_sqrt hε he)
    exact (hbefore j hj h).trans (mul_le_mul_of_nonneg_right he' (u.damping.weight_pos ..).le)
  obtain ⟨U,c,hsteps,hsize,hdiff⟩ := hnew hl
  have hpos := ht.nonneg r (j := N) le_rfl
  have hd (i : ℕ) (hi : i ∈ Ico (middle S H p M) N) :=
    hpos i (mem_Ico.mpr ⟨(hst.trans htm).trans (mem_Ico.mp hi).1,(mem_Ico.mp hi).2⟩)
  exact u.energy.append_update r.allowed hN h hj' q.hbase u.positive q.hL q.hP (u.last l)
    ht.det hd (ht.far.interval htm le_rfl) hsteps hsize hdiff
    (hbefore _ (hst.trans htm) le_rfl)

end Kirchhoff.Unified.Stage.Passive
