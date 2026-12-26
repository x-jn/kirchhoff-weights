module

public import Unified.RestoreWindow
public import Unified.RestoreChain
public import Unified.BootstrapObserved

@[expose] public section

/-!
# Uniform physical controls on the actual stopped intervals

Only the passive box, initial energy and single-arc stopping
conditions enter. The profile controls cost and drift without any
small-radius assumption on the active coordinates.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Damping.Arcs Damping.Waits

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {a R β α E K T A : ℝ} {ω δ : Label → ℝ} {ε : ℕ → ℝ} {z : c.Path} {r : Run}
    {U : ℕ → ℝ}

def Controls (c : Clock σ p M) (a R β K : ℝ) (U : ℕ → ℝ)
    (ω δ : Label → ℝ) (r : Run) : Prop :=
  ∀ s < c.N, ∃ w : Label → ℝ,
    Bounded (support M) β K (r.D s) (radius a R U c.short c.long c.out s)
      w (fun l => ω l / c.unit a R s) (c.drag a R δ s) (r.x s) (r.v s) ∧
    ∀ l ∈ passive M (c.owner s), |ω l / c.unit a R s| ≤
      K * radius a R U c.short c.long c.out s * w l

omit [NeZero p] in
theorem Controls.cost_le (h : c.Controls a R β K U ω δ r)
    (hd : ∀ s < c.N, r.D s ≤ T)
    (s : ℕ) (hs : s < c.N) :
    0 ≤ c.cost a R δ r s ∧
    c.cost a R δ r s ≤ (4 * ceiling K * T) * radius a R U c.short c.long c.out s := by
  obtain ⟨w,hb,_⟩ := h s hs
  obtain ⟨h₁,h₂⟩ := hb.loss_le (Set.right_mem_Icc.mpr hb.time)
  exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hd s hs)
      (mul_nonneg (by norm_num) hb.control.pos.le)) hb.scale)⟩

omit [NeZero p] in
theorem passive_ratio (h : Schedule a R U c.short c.long)
    (hA : 0 ≤ A) (hK : A ≤ K)
    (hω : ∀ l ∈ support M, |ω l| ≤ A * Damping.Waits.freq R a l.1)
    (s : ℕ) (l : Label) (hl : l ∈ passive M (c.owner s)) :
    |ω l / c.unit a R s| ≤ K * radius a R U c.short c.long c.out s *
      windowWeight a R M (c.owner s) l := by
  have hu : (c.unit a R s)⁻¹ ≤ radius a R U c.short c.long c.out s :=
    clock_le_err h.rpos h.growth h.one _
  have hfreq := one_le_freq h.scale h.growth.le l.1
  have h₀ : 0 ≤ Damping.Waits.freq R a l.1 := zero_le_one.trans hfreq
  have hu' := c.unit_pos h.apos h.rpos s
  rw [windowWeight,ite_eq_left hl,abs_div,abs_of_pos hu',div_eq_mul_inv,mul_right_comm K]
  exact mul_le_mul ((hω _ (Finset.mem_sdiff.mp hl).1).trans
    (mul_le_mul hK (by rw [sq];exact le_mul_of_one_le_right h₀ hfreq) h₀
      (hA.trans hK))) hu (inv_pos.mpr hu').le (mul_nonneg (hA.trans hK) (sq_nonneg _))

theorem Equations.controls (q : c.Equations a R β ω δ z r)
    (h : c.Launched a R β ω δ ε z r) (ht : c.Stopped a R ω ε r)
    (hw : Schedule a R U c.short c.long) (hsmall : c.Small α z)
    (hω : ∀ l ∈ support M, 0 < ω l)
    (hε : |ε 0| = 1) (hm : 0 ≤ c.margin β z 0) (h₀ : z.2.2 0 = E)
    (hd : ∀ s < c.N, r.D s ≤ T) (hsum : total a R U c.long ≤ 1)
    (hβ : 0 < β) (hβ' : β ≤ K) (hl : 1 ≤ K*β) (he : E ≤ K)
    (hK : a ≤ K) (hA : 0 ≤ A) (hR : A ≤ R) (h₁ : A*a ≤ K) (h₂ : (A*a)^2 ≤ K)
    (hf : ∀ l ∈ support M, |ω l| ≤ A * Damping.Waits.freq R a l.1)
    (hδ : ∀ l ∈ support M, 0 ≤ δ l ∧ δ l ≤ |ω l| ∧ δ l ≤ U l.1)
    (hc : SmallMoment a R α K T c.short) :
    c.Controls a R β K U ω δ r := by
  have hE (s : ℕ) (hs : s ≤ c.N) : c.energyAt z s ≤ E := by
    induction s with
    | zero =>
      rw [c.energyAt_eq z (Nat.zero_le _)]
      exact h₀.le
    | succ s ih =>
      have hn : 0 ≤ c.cost a R δ r s :=
        (h.restrict ht hs).loss_nonneg (ht.duration hs).1.le
          (fun l hl => div_nonneg (hδ l hl).1 (c.unit_pos hw.apos hw.rpos s).le)
      rw [q.account_step hs]
      exact (sub_le_self _ hn).trans (ih (Nat.le_of_succ_le hs))
  intro s hs
  have hstart := q.energy_start h ht hw.apos hw.rpos hω hε hm hs
  have hinit := hstart.trans_le ((hE s hs.le).trans he)
  have hu := h.window q.agrees hsmall hw hsum hβ hβ' hl hK hA hR h₁ h₂ hf hδ hc hs hinit
    (ht.duration hs).1.le (ht.duration hs).2.le (hd s hs)
  exact ⟨_,hu,passive_ratio hw hA
    ((le_mul_of_one_le_right hA hw.growth.le).trans h₁) hf s⟩

end Kirchhoff.Unified.Stage.Restore.Clock
