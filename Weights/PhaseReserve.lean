module

public import Weights.PhaseStep

@[expose] public section

/-!
# Preserving every old test along the edge induction

These results separate the uniform loss calculation from the analytical
construction of a new trajectory. The extension hypothesis in
'select_stages' only asks for a path within the specified error of the
selected model. It does not assume the lower bounds for that new path.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Finset Filter
open scoped Topology

variable {K M : ℕ} {H : Label → ℕ → Prop} {η c σ : ℝ} {D : ℕ → ℝ}

def reserve (η : ℝ) (D : ℕ → ℝ) (M : ℕ) : ℝ := 2*η - ∑ j ∈ range M, D j

@[simp] theorem reserve_zero (η : ℝ) (D : ℕ → ℝ) :
    reserve η D 0 = 2*η := by simp [reserve]

theorem reserve_succ (η : ℝ) (D : ℕ → ℝ) (M : ℕ) :
    reserve η D (M+1) = reserve η D M - D M := by
  rw [reserve, reserve, sum_range_succ]
  ring

theorem reserve_bounds (hD : ∀ m, 0 ≤ D m) (hs : Summable D)
    (ht : ∑' m, D m ≤ η) (M : ℕ) :
    η ≤ reserve η D M ∧ reserve η D M ≤ 2*η := by
  have hu := (hs.sum_le_tsum (range M) (fun m _ => hD m)).trans ht
  have hl := sum_nonneg (s := range M) (f := D) (fun m _ => hD m)
  unfold reserve
  constructor <;> linarith

/-- Taking a maximum over each window is harmless under a summable
termwise envelope independent of the preceding choices. This statement
includes the existence of the maximizing counts. -/
theorem maximum_budget (W : ℕ) (base : ℕ → ℕ) (cost : ℕ → ℕ → ℝ)
    (hcost : ∀ m n, n ∈ Icc (base m) (base m + W) → 0 ≤ cost m n ∧ cost m n ≤ D m)
    (hs : Summable D) (ht : ∑' m, D m ≤ η) :
    ∃ n : ℕ → ℕ, (∀ m, n m ∈ Icc (base m) (base m + W)) ∧
      (∀ m k, k ∈ Icc (base m) (base m + W) → cost m k ≤ cost m (n m)) ∧
      Summable (fun m => cost m (n m)) ∧
      (∑' m, cost m (n m)) ≤ η ∧
      ∀ M, η ≤ reserve η (fun m => cost m (n m)) M := by
  have ex (m : ℕ) := exists_max_image (Icc (base m) (base m + W)) (cost m)
    ⟨base m, mem_Icc.mpr ⟨le_rfl, Nat.le_add_right ..⟩⟩
  choose n hn hmax using ex
  have hp m := (hcost _ _ (hn m)).1
  have hu m := (hcost _ _ (hn m)).2
  have hsum : Summable (fun m => cost m (n m)) := Summable.of_nonneg_of_le hp hu hs
  have htotal := (hsum.tsum_le_tsum hu hs).trans ht
  exact ⟨n,hn,hmax,hsum,htotal,fun M => (reserve_bounds hp hsum htotal M).1⟩

/-- Old scores change by at most the same summable error at every later
stage. They have genuine limits and retain the common positive margin. -/
theorem score_limit (u : ℕ → Score) (hs : Summable D)
    (hold : ∀ M, Close K H M (u M) (u (M+1)) (D M))
    (hp : ∀ M, Pass K H M (u M) η)
    {i : Label} {a b : ℕ} (t : MarkTest K H i a b) :
    ∃ x : ℝ, Tendsto (fun M => u M i a b) atTop (𝓝 x) ∧ η ≤ |x| := by
  let f (m : ℕ) := u m i a b
  have hdist : Summable (fun m => dist (f m) (f (m+1))) := by
    rw [← summable_nat_add_iff b]
    refine Summable.of_nonneg_of_le (fun _ => dist_nonneg) ?_
      ((summable_nat_add_iff b).mpr hs)
    intro m
    rw [Real.dist_eq]
    exact hold (m+b) i a b t (Nat.le_add_left b m)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist (f := f) hdist)
  exact ⟨x,hx,ge_of_tendsto hx.abs ((eventually_ge_atTop b).mono
    (fun M hM => hp M i a b t hM))⟩

/-- Conditional induction principle for one-edge model constructions.

The data of the prefix can include its previous counts and its entire
trajectory. The relation 'extendsPath' expresses their required
compatibility after one modification. The proof chooses a single sequence
of states and counts. It uses the old model scores only on the old edges.
The construction of a comparable physical path is an explicit input. -/
theorem select_stages
    {X : ℕ → Type*} (ok : ∀ M, X M → Prop)
    (extendsPath : ∀ M, X M → ℕ → X (M+1) → Prop)
    (initial : X 0) (hinit : ok 0 initial)
    (base : ℕ → ℕ) (actual : ∀ M, X M → Score) (model : ∀ M, X M → ℕ → Score)
    {angles : Finset ℝ}
    (hσ : 0 < σ) (sep : Separated (width K) angles σ) (hc : 0 < c)
    (hp : 0 < η) (hη : 4 * η ≤ c * (σ/2))
    (hD : ∀ m, 0 ≤ D m) (hs : Summable D) (ht : ∑' m, D m ≤ η)
    (fixed : ∀ M x, ok M x → Pass K H M (actual M x) η →
      ∀ n ∈ Icc (base M) (base M + width K), ∀ i a b,
        MarkTest K H i a b → b ≤ M → model M x n i a b = actual M x i a b)
    (flight : ∀ M x, ok M x → Pass K H M (actual M x) η →
      ∀ i, M ∈ bands K i → H i M → H i (M+1) →
        Flight (width K) (base M) η (fun n => model M x n i M (M+1)))
    (moving : ∀ M x, ok M x → Pass K H M (actual M x) η →
      ∀ i a, MarkTest K H i a (M+1) → a < M →
        Moving (width K) (base M) angles σ c η (fun n => model M x n i a (M+1)))
    (extend : ∀ M x, ok M x → Pass K H M (actual M x) (reserve η D M) →
      ∀ n ∈ Icc (base M) (base M + width K),
        NewPass K H M (model M x n) (3*η) →
        Pass K H (M+1) (model M x n) (reserve η D M) →
        ∃ y, ok (M+1) y ∧ extendsPath M x n y ∧
          Close K H (M+1) (model M x n) (actual (M+1) y) (D M)) :
    ∃ (x : ∀ M, X M) (n : ℕ → ℕ), x 0 = initial ∧
      (∀ M, ok M (x M) ∧ n M ∈ Icc (base M) (base M + width K) ∧
        extendsPath M (x M) (n M) (x (M+1)) ∧
        Pass K H M (actual M (x M)) (reserve η D M) ∧
        Pass K H M (actual M (x M)) η ∧
        Close K H M (actual M (x M)) (actual (M+1) (x (M+1))) (D M) ∧
        NewPass K H M (actual (M+1) (x (M+1))) (3*η-D M)) ∧
      ∀ i a b, MarkTest K H i a b →
        ∃ z : ℝ, Tendsto (fun M => actual M (x M) i a b) atTop (𝓝 z) ∧ η ≤ |z| := by
  classical
  let Good (M : ℕ) := {x : X M // ok M x ∧ Pass K H M (actual M x) (reserve η D M)}
  let start : Good 0 := ⟨initial,hinit,pass_zero K H (actual 0 initial) (reserve η D 0)⟩
  have stage (M : ℕ) (x : Good M) :
      ∃ (n : ℕ) (y : Good (M+1)), n ∈ Icc (base M) (base M + width K) ∧
        extendsPath M x.val n y.val ∧
        Close K H M (actual M x.val) (actual (M+1) y.val) (D M) ∧
        NewPass K H M (actual (M+1) y.val) (3*η-D M) := by
    obtain ⟨hlo,hup⟩ := reserve_bounds hD hs ht M
    have hprev := x.property.2.weaken hlo
    have hfix := fixed M _ x.property.1 hprev
    obtain ⟨n,hn,hnew,hmodel,hcomp⟩ :=
      pick_step _ _ hσ sep hc hη (show reserve η D M ≤ 3*η by linarith)
        x.property.2 hfix (flight _ _ x.property.1 hprev) (moving _ _ x.property.1 hprev)
    obtain ⟨y,hy,hy',hclose⟩ := extend M _ x.property.1 x.property.2 n hn hnew hmodel
    obtain ⟨hall,hfresh⟩ := hcomp _ _ hclose
    rw [← reserve_succ] at hall
    refine ⟨n,⟨y,hy,hall⟩,hn,hy',?_,hfresh⟩
    intro i a b t hb
    have hv := hclose i a b t (by omega)
    rw [hfix _ hn i a b t hb] at hv
    exact hv
  choose count next hstep using stage
  let y := Nat.rec (motive := Good) start next
  let x (M : ℕ) := (y M).val
  have hold M : Close K H M (actual M (x M)) (actual (M+1) (x (M+1))) (D M) :=
    (hstep M (y M)).2.2.1
  have hall M : Pass K H M (actual M (x M)) η :=
    (y M).property.2.weaken (reserve_bounds hD hs ht M).1
  refine ⟨x,fun M => count M (y M),rfl,?_,?_⟩
  · intro M
    obtain ⟨hn,hpath,_,hfresh⟩ := hstep M (y M)
    exact ⟨(y M).property.1,hn,hpath,(y M).property.2,hall M,hold M,hfresh⟩
  · intro i a b t
    exact score_limit (fun M => actual M (x M)) hs hold hall t

end Kirchhoff.Weights.Phase
