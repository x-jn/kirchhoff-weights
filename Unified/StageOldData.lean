module

public import Unified.StageOldSample
public import Unified.TrialModel
public import Unified.StageLossConstants
public import Unified.RestoreRoles
public import Damping.SparseTrace
public import Damping.TransferWeights

@[expose] public section

/-!
# Comparing two physically sampled traces on the same old step

The previous trace uses fewer modes, but exactly the same
frequencies, physical clock and unperturbed mark. This constructs
the two inputs for the Lipschitz lemma at once.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Damping.Waits Damping.Arcs Finset
open Damping.Transfer.Modal (Trace cost cost_active cost_inactive decay relative)
open Damping.Sparse (runTrace)
open Loss (pad)

variable {σ : Type} {p M K s : ℕ} [NeZero p] (c : Clock σ p (M+1))
    {a R α μ β H T B B' L L' ε ε' : ℝ} {V : ℕ → ℝ}
    {r y : Run} {ω : Label → ℝ} {γ : ℝ → ℝ} {κ : Loss.Compact} {q : Loss.Input}

structure OldData (κ : Loss.Compact) (q : Loss.Input) (a R α μ β H T : ℝ)
    (V : ℕ → ℝ) (K : ℕ) (ω : Label → ℝ) (r y : Run) (s : ℕ) where
  m : ℝ
  τ : ℝ
  w : ℝ
  sign : ℝ
  ν : ℝ
  positive : 0 < m
  lower : 1 ≤ q.L
  charge : |lossLip H T m ν| ≤ q.L
  duration : |durationLip H T m ν| ≤ q.L
  transfer : |reducedLip H T m ν| ≤ q.L
  sectionData : OnSection (passive (M+1) (c.owner s)) (activeAt (c.owner s))
    (Damping.Transfer.Modal.cost a R Prod.fst (activeAt (c.owner s))) (r.x s) (r.v s)
    (pad (support M) (y.x s)) (pad (support M) (y.v s))
    (c.omitted s) m (q.J * c.trialWeight a R α V K s)
  hit : Hit T τ w sign ν (ω (c.omitted (s+1)) / c.unit a R s)
    (r.x s (c.omitted (s+1))) (r.v s (c.omitted (s+1))) (r.D s)
  hit' : Hit T τ w sign ν (ω (c.omitted (s+1)) / c.unit a R s)
    (y.x s (c.omitted (s+1))) (y.v s (c.omitted (s+1))) (y.D s)
  level : |energy (support (M+1)) β (r.x s) (r.v s) 0 -
    energy (support M) β (y.x s) (y.v s) 0| ≤ κ.radius a μ * c.trialWeight a R α V K s
  actual : ∀ i ∈ passive (M+1) (c.owner s),
    amp (r.x s i 0) (r.v s i 0) ≤ cutoff α c.short i.1
  old : ∀ i ∈ passive (M+1) (c.owner s),
    amp (pad (support M) (y.x s) i 0) (pad (support M) (y.v s) i 0) ≤ cutoff α c.short i.1
  variation : ∀ i ∈ passive (M+1) (c.owner s),
    deviation (r.x s) (r.v s) (pad (support M) (y.x s)) (pad (support M) (y.v s)) i ≤
      Real.sqrt (cutoff α c.short i.1) * c.trialWeight a R α V K s

theorem omitted_support (hs : s < c.N) :
    c.omitted s ∈ activeAt (c.owner s) ∧ c.omitted (s+1) ∈ activeAt (c.owner s) := by
  obtain ⟨e,i,j,rfl,h⟩ := c.locate hs
  rw [c.owner_eq (c.stamp_mem e i).1 (c.stamp_lt h),← c.stamp_succ e h,
    omitted,omitted,c.mark_stamp,c.mark_stamp]
  exact ⟨low_mem ..,low_mem ..⟩

variable {c}

theorem OldData.sample
    (v : (runTrace c β ω γ r).Valid a R B L H T ε V c.short c.long c.out c.N)
    (v' : (runTrace c.before β ω γ y).Valid a R B' L' H T ε'
      V c.short c.long c.out (c.center M))
    (hs : s < c.center M) (h : c.OldData κ q a R α μ β H T V K ω r y s) :
    ∃ x : Loss.Old (radius a R V c.short c.long c.out s),
      c.OldSample a R V (runTrace c β ω γ r) (runTrace c.before β ω γ y) s x ∧
      x.Trial a R α q.L (c.trialWeight a R α V K s) (κ.radius a μ) q.J c.short ∧
      |lossLip x.H x.T x.m x.ν| ≤ q.L ∧ |durationLip x.H x.T x.m x.ν| ≤ q.L ∧
      |reducedLip x.H x.T x.m x.ν| ≤ q.L := by
  have hn : s < c.N := hs.trans_le (c.strict.monotone (Nat.le_succ M))
  have hi : support M ⊆ support (M+1) := fun _ hk =>
    mem_support.mpr ((mem_support.mp hk).trans (Nat.lt_succ_self M))
  have he : passive (M+1) (c.owner s) ∪ activeAt (c.owner s) = support (M+1) :=
    (v.split hn).symm
  have ho := (c.before.low_mem_of_step (show s < c.before.N from hs)).2
  have ht : Hit T h.τ h.w h.sign h.ν (ω (c.omitted (s+1))/c.unit a R s)
      (pad (support M) (y.x s) (c.omitted (s+1)))
      (pad (support M) (y.v s) (c.omitted (s+1))) (y.D s) := by
    have hk : c.omitted (s+1) ∈ support M := ho
    rw [pad,pad,ite_eq_left hk,ite_eq_left hk]
    exact h.hit'
  have hp := Loss.pad_bounded hi (v'.full hs) (v.full hn).toWindow
  let x : Loss.Old (radius a R V c.short c.long c.out s) :=
    ⟨activeAt (c.owner s),passive (M+1) (c.owner s),c.omitted s,c.omitted (s+1),
      β,H,T,h.m,h.ν,h.τ,h.w,h.sign,q.J*c.trialWeight a R α V K s,r.D s,y.D s,
      Damping.Transfer.Modal.weight a R Prod.fst (activeAt (c.owner s)),
      Damping.Transfer.Modal.cost a R Prod.fst (activeAt (c.owner s)),relative a R (nodeGen c.short c.long c.out s) ω,
      decay a R β (nodeGen c.short c.long c.out s) ω γ,r.x s,r.v s,pad (support M) (y.x s),
      pad (support M) (y.v s),h.sectionData,by rw [he]; exact v.full hn,by rw [he]; exact hp,
      by rw [he]; exact (v.box s hn).difference,(c.omitted_support hn).2,h.hit,ht⟩
  refine ⟨x,⟨hs,hi,he,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨le_rfl,?_,?_,h.actual,h.old,h.variation⟩,h.charge,h.duration,h.transfer⟩
  · dsimp only [x]
    rw [he,Loss.pad_energy hi]
    exact h.level
  · intro i hi
    change Damping.Transfer.Modal.cost a R Prod.fst (activeAt (c.owner s)) i ≤ _
    rw [cost_inactive (mem_sdiff.mp hi).2]
    have hw := (v.box s hn).schedule
    exact le_mul_of_one_le_left (freq_pos hw.rpos hw.apos i.1).le h.lower

end Kirchhoff.Unified.Stage.Restore.Clock
