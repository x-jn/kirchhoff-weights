module

public import Weights.CutTransferGain
public import Weights.CutDecay
public import Weights.OldCutCompact
public import Weights.FactorsVariation

@[expose] public section

/-!
# Uniform transfer estimates on the compact reference ball

The closure of each set of tagged visits includes its own incident
fixed point. The same compact estimate controls comparisons between
two parameters and between a visit and a limiting periodic orbit.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference.Reference

open Filter Set Metric Modal Modal.Mark Cascade Cascade.MarkTemplates CutAssembly Coupled
open scoped Topology BoundedContinuousFunction

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {r : Fin 4} {h : Rates r}
    {m : MovingMarks β E B V y T} {P : Family a f g β E y T r} (X : Reference m P h)

def returnTag (d : Bool) : Fin 3 := if d then 2 else 0

def index (d : Bool) (n : ℕ) : ℤ := if d then n else -(n:ℤ)

def mark (d : Bool) (p : MovingMarks.Base r) : Chart r :=
  if d then m.right P h p else m.left P h p

def periodMatrix (d : Bool) := nativeMatrix P.b (returnTag d) (mark (m := m) (P := P) (h := h) d)

def ball : Set (MovingMarks.Base r) := closedBall ((β,E),h) X.d

private theorem mark_mem (d : Bool) {p : MovingMarks.Base r} (hp : p ∈ X.ball) :
    (p,mark (m := m) (P := P) (h := h) d p) ∈ Old.visitsOn X.ball X.x (returnTag d) := by
  have hn := Inverse.nominal_of_continued (X.continued p hp) X.rate
  have hs (j) : IsClosed (Old.visitsOn X.ball X.x j) := isClosed_closure
  cases d
  · apply (hs 0).mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hn.past)
    filter_upwards [eventually_lt_atBot (0 : ℤ)] with n hn
    exact Old.visit_mem (x := X.x) hp (Cut.tag_left hn)
  · apply (hs 2).mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hn.future)
    filter_upwards [eventually_gt_atTop (0 : ℤ)] with n hn
    exact Old.visit_mem (x := X.x) hp (Cut.tag_right hn)

structure TransferBounds (L η C : ℝ) : Prop where
  visits : ∀ p ∈ X.ball, ∀ q ∈ X.ball, ∀ ρ ∈ Icc 0 L, ∀ i : ℤ,
    ‖matrixStep P.b X.x i (p,ρ) - matrixStep P.b X.x i (q,ρ)‖ ≤ C * ρ * ‖p-q‖
  periods : ∀ p ∈ X.ball, ∀ q ∈ X.ball, ∀ ρ ∈ Icc 0 L, ∀ d,
    let U := periodMatrix (m := m) (P := P) (h := h) d
    ‖U (p,ρ) - U (q,ρ)‖ ≤ C * ρ * ‖p-q‖
  approach : ∀ p ∈ X.ball, ∀ ρ ∈ Icc 0 L, ∀ d n, 0 < n →
    let U := periodMatrix (m := m) (P := P) (h := h) d
    ‖matrixStep P.b X.x (index d n) (p,ρ) - U (p,ρ)‖ ≤ C * ρ * Real.exp (-η*n)

theorem transfer_bounds (L : ℝ) {η : ℝ} (hη : η ≤ X.μ) :
    ∀ᶠ C : ℝ in atTop, X.TransferBounds L η C := by
  have hs : IsCompact X.ball := isCompact_closedBall _ _
  have hx : ∀ p ∈ X.ball, ContinuousAt X.x p := fun p hp => (X.smooth p hp).1.continuousAt
  have hin := Old.inside_on (b := P.b) hs hx (fun p hp => (X.continued p hp).inside)
  have hh := eventually_all.mpr fun j =>
    compact_transfer (Old.compact_on hs (fun p hp => (hx p hp).continuousWithinAt) j) (hin j) L
  obtain ⟨M,hM,hm⟩ := ((eventually_gt_atTop 0).and hh).exists
  obtain ⟨A,_,ha⟩ := X.decay
  let K := max (1 + 2 * X.C) A
  have hK : 1 ≤ K := le_trans (by linarith only [X.bound]) (le_max_left (1 + 2*X.C) A)
  have hk : 2 * X.C ≤ K := le_trans (by linarith) (le_max_left (1 + 2*X.C) A)
  filter_upwards [eventually_ge_atTop (M*K)] with C hC
  have aux {p q : MovingMarks.Base r} {u v : Chart r} {j : Fin 3} {ρ N : ℝ}
      (hu : (p,u) ∈ Old.visitsOn X.ball X.x j)
      (hv : (q,v) ∈ Old.visitsOn X.ball X.x j) (hρ : ρ ∈ Icc 0 L)
      (hpq : ‖p-q‖ ≤ N) (huv : ‖u-v‖ ≤ K*N) :
      ‖cutTransfer P.b j ((p,u),ρ) - cutTransfer P.b j ((q,v),ρ)‖ ≤ C * ρ * N := by
    have hn := (norm_nonneg _).trans hpq
    have hpn : ‖(p,u)-(q,v)‖ ≤ K*N := by
      rw [Prod.norm_def]
      exact max_le (hpq.trans (le_mul_of_one_le_left hn hK)) huv
    refine (hm j _ hu _ hv _ hρ).trans ((mul_le_mul_of_nonneg_left hpn
      (mul_nonneg hM.le hρ.1)).trans ?_)
    rw [← mul_assoc,mul_right_comm M ρ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hρ.1) hn
  constructor
  · intro p hp q hq ρ hρ i
    have hi := ((X.x p - X.x q).norm_coe_le_norm i).trans (X.control.ordinary p hp q hq)
    exact aux (Old.visit_mem (x := X.x) hp (n := i) rfl) (Old.visit_mem (x := X.x) hq (n := i) rfl) hρ le_rfl
      (hi.trans (mul_le_mul_of_nonneg_right ((show X.C ≤ 2*X.C by linarith only [X.bound]).trans hk)
        (norm_nonneg _)))
  · intro p hp q hq ρ hρ d
    have ht := X.marks_lipschitz p hp q hq
    apply aux (X.mark_mem d hp) (X.mark_mem d hq) hρ le_rfl
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
    cases d
    · exact ht.1
    · exact ht.2
  · intro p hp ρ hρ d n hn U
    have hi : Cut.tag (index d n) = returnTag d := by
      cases d
      · exact Cut.tag_left (by simp [index,hn])
      · exact Cut.tag_right (by simp [index,hn])
    have he : ‖X.x p (index d n) - mark (m := m) (P := P) (h := h) d p‖ =
        ‖X.deviation d n p‖ := by cases d <;> rfl
    rw [matrixStep,hi]
    apply aux (N := Real.exp (-η*n)) (Old.visit_mem (x := X.x) hp hi) (X.mark_mem d hp) hρ
      (by rw [sub_self,norm_zero]; positivity)
    rw [he]
    have hd : ‖X.deviation d n p‖ ≤ X.size d n p := le_add_of_nonneg_right (norm_nonneg _)
    refine (hd.trans (ha p hp d n)).trans ?_
    exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hη) (Nat.cast_nonneg _))) (Real.exp_pos _).le
        (zero_le_one.trans hK)

end Kirchhoff.Weights.CutReference.Reference
