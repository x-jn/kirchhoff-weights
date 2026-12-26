module

public import Kirchhoff.Gevrey.StationaryScale
public import Kirchhoff.Gevrey.AlignedWalk

@[expose] public section

/-!
# Stationarity on the trial nodes

Here a three-node return estimate is stated directly with the edge,
chart and cut-depth conventions of the Kirchhoff trial tables. The
estimate is needed on each clipped solution separately. The uniform
central bounds are then available at every inserted step and at the
extra return beyond the artificial comparison endpoint.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Stationary

open Kirchhoff.Cascade Cascade.Directions Cascade.Trial Real Scale

variable {a : ℝ} {L : Shift} {α ν θ K C ε : ℝ} {J D N B i m : ℕ} {w : ℕ → ℕ} {out : Bool}
  {e : Fin (4*N)}

def mark {N : ℕ} (e : Fin (4*N)) (out : Bool) := if out then e.val else e.val + 1

/-- The chronological index on either half, clipped after its final node. -/
def atNode (w : ℕ → ℕ) (e : Fin (4*N)) (out : Bool) (i : ℕ) : Node N w :=
  node e.isLt
    (show (if out then min i (w e.val) else w e.val + 1 + min i (w (e.val+1))) ≤
      Trial.length w e.val by unfold Trial.length; split <;> omega)

@[simp] theorem edge_at (w : ℕ → ℕ) (e : Fin (4*N)) (out : Bool) (i : ℕ) :
    edge (atNode w e out i) = e.val := rfl

@[simp] theorem gen_at (w : ℕ → ℕ) (e : Fin (4*N)) (out : Bool) (i : ℕ) :
    gen (atNode w e out i) = e.val/4 := rfl

theorem index_at (hi : i ≤ w (mark e out)) :
    index (atNode w e out i) = if out then i else w e.val + 1 + i := by
  cases out <;> simp [mark] at hi <;> simp [atNode, min_eq_left hi]

@[simp] theorem chart_at (w : ℕ → ℕ) (e : Fin (4*N)) (out : Bool) (i : ℕ) :
    chart (atNode w e out i) = mark e out := by
  cases out <;> simp [chart, mark, atNode]; omega

theorem step_at (hi : i < w (mark e out)) :
    Step (atNode w e out i) (atNode w e out (i+1)) := by
  refine ⟨rfl, ?_⟩
  rw [index_at hi.le, index_at (show i+1 ≤ w (mark e out) from hi)]
  split <;> omega

theorem depth_at (hi : i ≤ w (mark e out)) :
    Trial.depth (atNode w e out i) = if out then w (mark e out)-i else i := by
  rw [Trial.depth, index_at hi, edge_at]
  cases out <;> simp [mark] at hi ⊢ <;> omega

theorem lesser_depth (hi : i < w (mark e out)) :
    min (Trial.depth (atNode w e out i)) (Trial.depth (atNode w e out (i+1))) =
      depth out (w (mark e out)) i := by
  rw [depth_at hi.le, depth_at (show i+1 ≤ w (mark e out) from hi)]
  unfold depth
  split <;> omega

theorem mark_range (e : Fin (4*N)) (out : Bool) :
    e.val/4 ≤ mark e out/4 ∧ mark e out/4 ≤ e.val/4+1 := by
  unfold mark
  split <;> omega

/-- Every genuine central return is indexed by a chronological central
time on one of the two halves. A return cannot traverse the flight. -/
theorem central_step {s t : Node N w} (hs : Step s t) (hc : chart s = chart t)
    (hz : Aligned.Central s) :
    ∃ (o : Bool) (i : ℕ), atNode w s.1 o i = s ∧ atNode w s.1 o (i+1) = t ∧
      w (mark s.1 o) ≤ 3*i ∧ 3*i ≤ 2*w (mark s.1 o) := by
  have he : edge t = s.1.val := hs.1.symm
  have hi := hs.2
  have hle := index_le t
  have hl := hz.lower
  have hu := hz.upper
  rw [he, Trial.length] at hle
  rw [chart,chart,he] at hc
  rw [chart,Trial.depth] at hl hu
  change (if index s ≤ w s.1.val then s.1.val else s.1.val+1) = _ at hc
  by_cases h : index s ≤ w (edge s)
  · rw [ite_eq_left h, ite_eq_left h] at hl hu
    change index s ≤ w s.1.val at h
    rw [ite_eq_left h] at hc
    have ht : index t ≤ w s.1.val := by split at hc <;> omega
    refine ⟨true,index s,node_ext rfl (by rw [index_at (e := s.1) (out := true) h]; rfl),
      node_ext he.symm ?_,?_,?_⟩
    · have hh : index s + 1 ≤ w (mark s.1 true) := hi ▸ ht
      rw [index_at hh, hi]
      rfl
    · change w s.1.val ≤ 3 * index s
      change 3 * (w s.1.val - index s) ≤ 2 * w s.1.val at hu
      omega
    · change 3 * index s ≤ 2 * w s.1.val
      change w s.1.val ≤ 3 * (w s.1.val - index s) at hl
      omega
  · rw [ite_eq_right h, ite_eq_right h] at hl hu
    change ¬ index s ≤ w s.1.val at h
    let k := index s - (w s.1.val + 1)
    have hk : k+1 ≤ w (mark s.1 false) := by simp [k,mark]; omega
    refine ⟨false,k,node_ext rfl ?_,node_ext he.symm ?_,hl,hu⟩
    · rw [index_at (Nat.le_of_succ_le hk)]
      simp only [Bool.false_eq_true, ite_false]
      unfold k
      omega
    · rw [index_at hk]
      simp only [Bool.false_eq_true, ite_false]
      unfold k
      omega


/-- Return estimates on the actual table. There are no hypotheses about
the changes at flights or joins. In particular, the two sides of a local
triple always use the same mark. -/
structure OnNodes (M : ℕ → PairOp) (α θ C ε : ℝ) (ζ : ℕ → ℝ) (D : ℕ)
    (x : Node N w → Pair) : Prop where
  exponent : 0 < α
  constant : 0 ≤ C
  width : 0 ≤ ε
  motion : ∀ j, 0 ≤ ζ j
  close : ∀ s t, Step s t → chart s = chart t →
    D ≤ min (Trial.depth s) (Trial.depth t) →
    ‖x t - x s‖ ≤ C * (ε + fade α D)
  local_bound : ∀ s t u, Step s t → Step t u → chart s = chart t → chart t = chart u →
    D ≤ min (Trial.depth s) (Trial.depth t) → D ≤ min (Trial.depth t) (Trial.depth u) →
    ‖(x u - x t) - M (chart s) (x t - x s)‖ ≤ θ*‖x t - x s‖ +
      C * (fade α (min (min (Trial.depth s) (Trial.depth t))
        (min (Trial.depth t) (Trial.depth u))) + ζ (gen s))

namespace OnNodes

variable {x : Node N w → Pair} {M : ℕ → PairOp} {ζ : ℕ → ℝ}

theorem half (h : OnNodes M α θ C ε ζ D x) (e : Fin (4*N)) (out : Bool) :
    Half (M (mark e out)) α θ C ε (ζ (e.val/4)) out (w (mark e out)) D
      (fun i => x (atNode w e out i)) := by
  have aux (i : ℕ) (hi : i < w (mark e out)) (hd : D ≤ depth out (w (mark e out)) i) :=
    h.close _ _ (step_at hi) (by simp) (by rw [lesser_depth hi]; exact hd)
  refine ⟨h.exponent,h.constant,h.width,h.motion _,?_,?_,?_⟩
  · intro hn
    apply aux <;> cases out <;> simp [start,depth] at * <;> omega
  · intro hn
    apply aux <;> cases out <;> simp [stop,depth] at * <;> omega
  · intro i hi hd he
    have hi' : i < w (mark e out) := Nat.lt_of_succ_lt hi
    have hh := h.local_bound _ _ _ (step_at hi') (step_at hi) (by simp) (by simp)
      (by rw [lesser_depth hi']; exact hd) (by rw [lesser_depth hi]; exact he)
    rw [lesser_depth hi', lesser_depth hi, chart_at, gen_at] at hh
    exact hh

theorem middle (h : OnNodes M α θ C (eps J) (tol a J) D x)
    (hl : Layers a L ν J D) (hw : Waits a L B J w) (hm : Monotone (H a L J))
    (hG : ∀ j, Green (M j) ν θ K) (hν : ν ≤ α) {s t : Node N w}
    (hs : Step s t) (hc : chart s = chart t) (hz : Aligned.Central s) :
    ‖x t - x s‖ ≤ 5*K*C*tol a J (gen s) := by
  obtain ⟨o,i,h₁,h₂,hi,hi'⟩ := central_step hs hc hz
  have hn := (hm (mark_range s.1 o).1).trans (hw.lower (mark s.1 o))
  have hb := hl.middle (h.half s.1 o) (hG _) hν hn hi hi'
  simp only [h₁,h₂] at hb
  exact hb

end OnNodes



namespace OnNodes

variable {x : Node N w → Pair} {M : ℕ → PairOp} {b P : ℕ} {v : ℕ → ℕ}

/-- The skipped returns may be at different places in two actual
solutions. Each single discrepancy can be bounded on its own. -/
theorem inserted (h : OnNodes M α θ C (eps J) (tol a J) D x)
    (hl : Layers a L ν J D) (hw : Waits a L B J w) (hm : Monotone (H a L J))
    (hG : ∀ j, Green (M j) ν θ K) (hν : ν ≤ α)
    (p : Aligned.Plan m b P N v w) {s t : Node P v} (hs : Step s t) :
    ‖x (p.embed t) - x (p.walk hs 0 (Nat.zero_le _))‖ ≤
      (p.gap s t : ℝ) * (5*K*C*tol a J (gen s)) := by
  apply p.inserted_cost hs
  intro _ r q hr he hc hc' hz _
  have he' : gen r = gen s := by rw [gen,gen,he,hs.1]
  rw [← he']
  exact h.middle hl hw hm hG hν hr (hc.trans hc'.symm) hz

/-- A further return exists in the actual last chart even if the
alignment terminates strictly before the true end. -/
theorem final_next (h : OnNodes M α θ C (eps J) (tol a J) D x)
    (hl : Layers a L ν J D) (hw : Waits a L B J w) (hm : Monotone (H a L J))
    (hG : ∀ j, Green (M j) ν θ K) (hν : ν ≤ α)
    (p : Aligned.Plan m b P N v w) {s : Node P v} (hs : Aligned.Final s) :
    ∃ t, Step (p.embed s) t ∧ chart t = 4*P ∧ Trial.depth t = v (4*P)+1 ∧
      Aligned.Central t ∧ ‖x t - x (p.embed s)‖ ≤ 5*K*C*tol a J (gen s) := by
  obtain ⟨t,ht,hc,hd,hz⟩ := p.final_next hs
  exact ⟨t,ht,hc,hd,hz,h.middle hl hw hm hG hν ht
    ((p.final_chart hs).trans hc.symm) (p.final_central hs)⟩

theorem variation (h : OnNodes M α θ C (eps J) (tol a J) D x)
    (hw : Waits a L B J w) (hG : ∀ j, Green (M j) ν θ K) (hν : ν ≤ α)
    (e : Fin (4*N)) (out : Bool) :
    (∑ i ∈ Finset.Ico (start out D) (stop out (w (mark e out)) D),
      ‖x (atNode w e out (i+1)) - x (atNode w e out i)‖) ≤
      K*C * ((3+4*a) * H a L J (e.val/4) * tol a J (e.val/4) +
         2/(1-exp (-ν)) * (eps J + fade α D)) := by
  have hn : w (mark e out) ≤ Trial.length w e.val := by
    unfold mark Trial.length
    split <;> omega
  have hn' := (Nat.cast_le (α := ℝ) |>.mpr hn).trans (hw.steps _)
  apply ((h.half e out).variation (hG _) hν).trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_right hn' (h.motion _)) _)
    (mul_nonneg (zero_le_one.trans (hG (mark e out)).constant) h.constant)

end OnNodes

open Cascade.MarkedFrames

/-- Cost of the endpoint difference when the additional two returns
satisfy the comparison equation at the common nominal block. -/
theorem endpoint {A : PairOp} (ha : Block A) {x x' y y' : Pair} {δ η : ℝ}
    (hx : ‖x' - x‖ ≤ η) (hy : ‖y' - y‖ ≤ η)
    (hr : ‖(x' - y') - A (x - y)‖ ≤ δ) :
    ‖x-y‖ ≤ frameBound A ^ 2 / (1-|(axes A).b⁻¹|) * (δ+2*η) := by
  apply (displacement ha _).trans
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sq_nonneg _) (sub_nonneg.mpr (block_gap ha).le))
  rw [show x-y-A (x-y) = ((x'-y')-A (x-y)) - ((x'-x) - (y'-y)) by abel]
  apply (norm_sub_le ..).trans
  apply (add_le_add hr ((norm_sub_le ..).trans (add_le_add hx hy))).trans_eq
  ring

#print axioms uniform
#print axioms Half.variation
#print axioms Half.central
#print axioms eventually_variation
#print axioms eventually_layers
#print axioms OnNodes.variation
#print axioms OnNodes.inserted
#print axioms OnNodes.final_next
#print axioms endpoint


end Kirchhoff.Gevrey.Stationary
