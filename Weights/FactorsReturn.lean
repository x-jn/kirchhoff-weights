module

public import Weights.FactorsCut

@[expose] public section

/-!
# Transfer and time estimates for a perturbed connection

The sup norm on the entire section sequence gives uniform control for
all flights at once. A geometric estimate for the perturbed sequence
then gives the same exponent for the transfers to the two limiting
periods, in their respective section frames.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Modal Modal.Mark ParameterBounds Metric Set BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
    {b : Cut r k} {p : Cut.Base ι} {x : ℤ →ᵇ Coords r} {l u : Coords r}
    {μ C K R B δ ρ : ℝ}

private theorem step_near {j : Fin 3} {S : Set (Params r × ℝ)}
    (hb : 0 < B) (h : Bound S R B (cutStep b j)) (hd : δ ≤ R)
    {z w : Params r × ℝ} (hz : z ∈ S) (hw : ‖w - z‖ ≤ δ) :
    w ∈ cthickening R S ∧ ‖cutStep b j w - cutStep b j z‖ ≤ B * δ := by
  have hw' : w ∈ cthickening R S :=
    closedBall_subset_cthickening hz R (mem_closedBall.mpr
      ((dist_eq_norm w z).le.trans (hw.trans hd)))
  have hz' : z ∈ cthickening R S := closedBall_subset_cthickening hz R
    (mem_closedBall_self (((norm_nonneg _).trans hw).trans hd))
  exact ⟨hw',(h.change w hw' z hz').trans (mul_le_mul_of_nonneg_left hw hb.le)⟩

private theorem triple_change {p' : Cut.Base ι} {y y' : Coords r} {ρ' : ℝ}
    (hp : ‖p'-p‖ ≤ δ) (hy : ‖y'-y‖ ≤ δ) (hr : |ρ'-ρ| ≤ δ) :
    ‖((p',y'),ρ') - ((p,y),ρ)‖ ≤ δ := by
  rw [← dist_eq_norm, Prod.dist_eq, Prod.dist_eq, Real.dist_eq,
    dist_eq_norm p' p, dist_eq_norm y' y]
  exact max_le (max_le hp hy) hr

private theorem same_input {j : Fin 3} {S : Set (Params r × ℝ)}
    (hb : 0 < B) (h : Bound S R B (cutStep b j))
    {y y' : Coords r} (hy : ((p,y),ρ) ∈ cthickening R S)
    (hy' : ((p,y'),ρ) ∈ cthickening R S) (he : ‖y - y'‖ ≤ δ) :
    ‖cutStep b j ((p,y),ρ) - cutStep b j ((p,y'),ρ)‖ ≤ B * δ := by
  have hδ := (norm_nonneg _).trans he
  refine (h.change _ hy _ hy').trans (mul_le_mul_of_nonneg_left ?_ hb.le)
  exact triple_change (by simpa using hδ) he (by simpa using hδ)

/-- All step norms are product norms. They bound the absolute difference
of times and the operator norm difference with the same constant. -/
theorem uniform_steps (h : b.Continued μ C K p x l u) (ρ : ℝ) :
    ∃ R B : ℝ, 0 < R ∧ 0 < B ∧
      ∀ (p' : Cut.Base ι) (x' : ℤ →ᵇ Coords r) (l' u' : Coords r) (ρ' δ : ℝ),
        δ ≤ R → ‖p'-p‖ ≤ δ → ‖x'-x‖ ≤ δ → ‖l'-l‖ ≤ δ → ‖u'-u‖ ≤ δ → |ρ'-ρ| ≤ δ →
        let s := fun n => cutStep b (Cut.tag n) ((p,x n),ρ)
        let s' := fun n => cutStep b (Cut.tag n) ((p',x' n),ρ')
        let L := cutStep b 0 ((p,l),ρ)
        let L' := cutStep b 0 ((p',l'),ρ')
        let U := cutStep b 2 ((p,u),ρ)
        let U' := cutStep b 2 ((p',u'),ρ')
        (∀ n : ℤ, ‖s' n - s n‖ ≤ B * δ) ∧ ‖L'-L‖ ≤ B * δ ∧ ‖U'-U‖ ≤ B * δ ∧
        ∀ μ' C', Cut.Geometric μ' C' x' l' u' →
          (∀ n : ℕ, ‖s' (-((n+1 : ℕ):ℤ)) - L'‖ ≤ B * (C' * Real.exp (-μ' * (n+1)))) ∧
          (∀ n : ℕ, ‖s' ((n:ℤ)+1) - U'‖ ≤ B * (C' * Real.exp (-μ' * n))) := by
  obtain ⟨R,B,hR,hB,hb⟩ := sample_bounds h ρ
  refine ⟨R,B,hR,hB,?_⟩
  intro p' x' l' u' ρ' δ hd hp hx hl hu hr s s' L L' U U'
  have hn (n : ℤ) : ‖x' n - x n‖ ≤ δ := (norm_coe_le_norm (x'-x) n).trans hx
  have hs (n : ℤ) := step_near hB (hb (Cut.tag n)).2 hd
    (sample_visit b p x l u ρ n) (triple_change hp (hn n) hr)
  have hL := step_near hB (hb 0).2 hd (sample_left h ρ) (triple_change hp hl hr)
  have hU := step_near hB (hb 2).2 hd (sample_right h ρ) (triple_change hp hu hr)
  refine ⟨fun n => (hs n).2,hL.2,hU.2,?_⟩
  intro μ' C' hg
  constructor
  · intro n
    have ht : Cut.tag (-((n+1 : ℕ):ℤ)) = 0 := Cut.tag_left (by omega)
    have hm := (hs (-((n+1 : ℕ):ℤ))).1
    rw [ht] at hm
    unfold s'
    rw [ht]
    have he : ‖x' (-((n+1 : ℕ):ℤ)) - l'‖ ≤ C' * Real.exp (-μ' * (n+1)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using hg.past (n+1)
    exact same_input hB (hb 0).2 hm hL.1 he
  · intro n
    have ht : Cut.tag ((n:ℤ)+1) = 2 := Cut.tag_right (by omega)
    have hm := (hs ((n:ℤ)+1)).1
    rw [ht] at hm
    unfold s'
    rw [ht]
    exact same_input hB (hb 2).2 hm hU.1 (hg.future n)

end Kirchhoff.Weights.Coupled
