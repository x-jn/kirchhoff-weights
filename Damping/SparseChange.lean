module

public import Damping.SparseReadings
public import Damping.SparseValid

@[expose] public section

/-!
# Parameter variation in the measured guide

At a switch the same physical vector determines two parameters.
The first uses the passive labels of the ending edge and the
second uses those of the starting edge.  The two values are
charged to the closing reading, independently of the jump size.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade
open Kirchhoff.Cascade.UniformInverse (first last)
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Damping.Transfer.Modal (Guide)

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {a R β C J T m : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {sign U : ℕ → ℝ} {z : c.Path} {y : Run}
    {Q : Set (ℝ × ℝ)} {X : Guide Label Q}

theorem runTrace_parameter
    (h : c.Launched a R β ω (fun i => Real.sqrt β * γ (ω i)) sign z y)
    {e : Fin M} {j s : ℕ} {i : c.Time e}
    (ho : c.owner j = e.val) (hi : c.stamp e i = s) (hs : s < c.N) :
    (runTrace c β ω γ y).param j s = c.parameters β sign z e i := by
  change Arcs.parameter (support M) (passive M (c.owner j)) β (y.x s) (y.v s) 0 = _
  rw [ho]
  exact (c.parameter_eq_of_pairs e i hi (h s hs).2).symm

theorem runTrace_change
    (h : c.Launched a R β ω (fun i => Real.sqrt β * γ (ω i)) sign z y)
    {e : Fin M} {s : ℕ} {i : c.Time e}
    (hi : c.stamp e i = s) (hs : s < c.N) :
    dist (c.parameters β sign z e i) ((runTrace c β ω γ y).param s s) ≤
      Bootstrap.change (c.parameters β sign z) ⟨e,i⟩ := by
  have hd := c.stamp_mem e i
  rw [hi] at hd
  rcases hd.2.eq_or_lt with hs'|hs'
  · have hi' : i = last _ _ := c.stamp_injective e (hi.trans (hs'.trans (c.stamp_last e).symm))
    have hn : e.val + 1 < M := c.strict.lt_iff_lt.mp (hs'.symm.trans_lt hs)
    let f : Fin M := ⟨e.val+1,hn⟩
    have ho : c.owner s = f.val := c.owner_eq hs'.ge (hs'.trans_lt (c.strict (Nat.lt_succ_self _)))
    have hi'' : c.stamp f (first _ _) = s := (c.stamp_first f).trans hs'.symm
    rw [runTrace_parameter h ho hi'' hs,hi']
    simp [Bootstrap.change,last,hn,f]
  rw [runTrace_parameter h (c.owner_eq hd.1 hs') hi hs,dist_self]
  exact change_positive c _ _

theorem runTrace_variation
    (h : c.Launched a R β ω (fun i => Real.sqrt β * γ (ω i)) sign z y)
    (hx : ∀ j < c.N, X.AtStep (runTrace c β ω γ y) a R C J T m U c.short c.long c.out c.N j)
    (ht : ∀ j, j+1 = c.N → X.arrive j = X.source j ∧ X.source (j+1) = X.source j)
    {e : Fin M} {i k : c.Time e} (hk : k.val = i.val+1) :
    let j := c.stamp e i
    let q := c.parameters β sign z
    dist (X.source j) (X.arrive j) + dist (X.arrive j) (X.source (j+1)) ≤
      Bootstrap.change q ⟨e,i⟩ + Bootstrap.change q ⟨e,k⟩ := by
  intro j q
  have hs : c.stamp e k = j+1 := c.stamp_succ e hk
  have hj : j+1 ≤ c.N := hs.symm.trans_le (c.stamp_le e k)
  rcases hj.eq_or_lt with hj'|hj'
  · rw [(ht j hj').1,(ht j hj').2,dist_self,zero_add]
    exact add_nonneg (change_positive c _ _) (change_positive c _ _)
  have ho : c.owner j = e.val := c.owner_eq (c.stamp_mem e i).1 (c.stamp_lt hk)
  have hstep := hx j hj
  change dist (X.source j).val (X.arrive j).val +
    dist (X.arrive j).val (X.source (j+1)).val ≤ _
  rw [hstep.source,hstep.target hj',(hx _ hj').source,
    runTrace_parameter h ho (show c.stamp e i = j from rfl) hj,
    runTrace_parameter h ho hs hj',change_step c q hk]
  exact add_le_add le_rfl (runTrace_change h hs hj')

end Damping.Sparse
