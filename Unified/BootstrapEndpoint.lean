module

public import Unified.RestoreRun
public import Damping.ArcsUnique

@[expose] public section

/-!
# Closed arcs ending exactly at a section

An orbit given only up to its terminal section has no prescribed
continuation past that section. Each finite initial value problem
can be continued independently. A transverse oriented endpoint
then gives an interior hit of the continued arc.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.EdgeTypes Damping.Arcs Set Restore Filter
open scoped Topology

theorem oriented_hit {T D ρ d ε : ℝ} {b x v : ℝ → ℝ}
    (h : Damped T ρ d b x v) (hp : 0 < D) (hl : D < T) (hε : |ε| = 1)
    (hx : x D = 0) (hv : 0 < ε * (ρ * v D)) :
    ∃ w m, Hit T D w ε m ρ x v D := by
  have hi := Icc_mem_nhds hp hl
  have ht : ContinuousAt (fun t => ε * (ρ * v t)) D :=
    continuousAt_const.mul (continuousAt_const.mul
      ((h D ⟨hp.le,hl.le⟩).2.hasDerivAt hi).continuousAt)
  let m := ε * (ρ * v D) / 2
  have hm : 0 < m := half_pos hv
  have hn : {t | m < ε * (ρ * v t)} ∈ 𝓝 D :=
    ht (Ioi_mem_nhds (half_lt_self hv))
  obtain ⟨w,hw,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (Ioo_mem_nhds hp hl) hn)
  have hs : Icc (D - w/2) (D + w/2) ⊆ Ioo (0:ℝ) T ∩ {t | m < ε * (ρ * v t)} := by
    rw [← Real.closedBall_eq_Icc]
    exact (Metric.closedBall_subset_ball (half_lt_self hw)).trans hb
  have hr := half_pos hw
  have hd : D - w/2 ≤ D + w/2 := (sub_le_self D hr.le).trans (le_add_of_nonneg_right hr.le)
  have hg : Gate T D (w/2) ε m :=
    ⟨hε,hm,hr,(hs (left_mem_Icc.mpr hd)).1.1,(hs (right_mem_Icc.mpr hd)).1.2⟩
  obtain ⟨t,ht',_⟩ := hg.cross h (show |x D| ≤ 0 by rw [hx,abs_zero])
    (mul_pos hm hr) (fun _ hu => (show m < _ from (hs hu).2).le)
  exact ⟨_,_,(ht'.unique D hg.center hx).symm ▸ ht'⟩

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {a R β : ℝ} {ω δ : Label → ℝ} {ε : ℕ → ℝ}
    {z : c.Path} {r : Restore.Run}

/-- The velocity and displacement are evaluated at the given endpoint.
No sign or monotonicity beyond that time is assumed. -/
def Crossings (c : Clock σ p M) (ε : ℕ → ℝ) (r : Restore.Run) : Prop :=
  ∀ s < c.N, 0 < r.D s ∧ r.D s ≤ r.T s ∧ |ε (s+1)| = 1 ∧
    r.x s (c.omitted (s+1)) (r.D s) = 0 ∧ 0 < ε (s+1) * r.v s (c.omitted (s+1)) (r.D s)

theorem extend_crossings (ha : 0 < a) (hR : 0 < R) (hβ : 0 < β)
    (hw : ∀ l ∈ support M, 0 < ω l) (hd : ∀ l ∈ support M, 0 ≤ δ l)
    (h : c.Launched a R β ω δ ε z r) (hx : Crossings c ε r) :
    ∃ y : Restore.Run, y.D = r.D ∧ c.Launched a R β ω δ ε z y ∧ c.Stopped a R ω ε y ∧
      ∀ s < c.N, Agree (support M) (r.D s) (r.x s) (r.v s) (y.x s) (y.v s) := by
  have haux (s : ℕ) : ∃ x v : Label → ℝ → ℝ,
      IsArc (support M) β (fun l => ω l / c.unit a R s) (c.drag a R δ s)
        x v (Icc 0 (r.D s+1)) ∧
      (s < c.N → Agree (support M) (r.D s) (r.x s) (r.v s) x v) := by
    have hu := c.unit_pos ha hR s
    obtain ⟨x,v,_,_,_,huq⟩ := support_exists (support M) hβ
      (fun l => ω l / c.unit a R s) (c.drag a R δ s)
      (fun l hl => div_nonneg (hd l hl) hu.le)
      (fun l => r.x s l 0) (fun l => r.v s l 0) (r.D s)
    obtain ⟨u,w,hi,_,hs',_⟩ := support_exists (support M) hβ
      (fun l => ω l / c.unit a R s) (c.drag a R δ s)
      (fun l hl => div_nonneg (hd l hl) hu.le)
      (fun l => r.x s l 0) (fun l => r.v s l 0) (r.D s+1)
    refine ⟨u,w,hs',?_⟩
    intro hlt t ht i hmem
    have h₁ := huq _ _ (fun _ _ => ⟨rfl,rfl⟩)
      ((h s hlt).1.mono (Icc_subset_Icc_right (hx s hlt).2.1)) t ht i hmem
    have h₂ := huq _ _ hi (hs'.mono (Icc_subset_Icc_right (le_add_of_nonneg_right zero_le_one)))
      t ht i hmem
    exact ⟨h₁.1.symm.trans h₂.1,h₁.2.symm.trans h₂.2⟩
  choose x v hs using haux
  refine ⟨⟨fun s => r.D s+1,x,v,r.D⟩,rfl,?_,?_,fun s => (hs s).2⟩
  · intro s hlt
    refine ⟨(hs s).1,?_⟩
    intro i hi
    have he := (hs s).2 hlt 0 (left_mem_Icc.mpr (hx s hlt).1.le) i hi
    exact (Prod.ext he.1.symm he.2.symm).trans ((h s hlt).2 i hi)
  intro s hlt
  let l := c.omitted (s+1)
  have hl : l ∈ support M := (c.low_mem_of_step hlt).2
  obtain ⟨hp,_,hε,hzero,hv⟩ := hx s hlt
  have he := (hs s).2 hlt _ (right_mem_Icc.mpr hp.le) l hl
  have harc : Damped (r.D s+1) (ω l / c.unit a R s) (c.drag a R δ s l)
      (stiffness (support M) β (x s)) (x s l) (v s l) :=
    fun t ht => (hs s).1 t ht l hl
  refine ⟨r.D s,oriented_hit harc hp (lt_add_one _) hε (he.1.symm.trans hzero) ?_⟩
  change 0 < ε (s+1) * (ω l / c.unit a R s * v s l (r.D s))
  rw [← he.2,mul_left_comm]
  exact mul_pos (div_pos (hw _ hl) (c.unit_pos ha hR s)) hv

end Kirchhoff.Unified.Stage.Bootstrap
