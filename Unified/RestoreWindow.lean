module

public import Unified.RestoreRoles
public import Unified.RestoreChain
public import Unified.JoinArc

@[expose] public section

/-!
# Comparison windows along the recovered chain

Only passive labels have a nonzero weight. The weight is exactly
the square of the generation frequency, so the second initial moment
supplies the bound simultaneously at all steps.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore

open Cascade Damping.Arcs Damping.Waits

def windowWeight (a R : ℝ) (M m : ℕ) (l : Label) : ℝ :=
  if l ∈ passive M m then Damping.Waits.freq R a l.1 ^ 2 else 0

variable {M m : ℕ} {a R β K A T : ℝ} {U S H : ℕ → ℝ} {ω δ : Label → ℝ}

theorem spectral_window (h : Schedule a R U S H) (ht : total a R U H ≤ 1)
    (hβ : 0 < β) (hβ' : β ≤ K) (hl : 1 ≤ K*β) (hT : 0 ≤ T)
    (hK : a ≤ K) (hA : 0 ≤ A) (hR : A ≤ R) (h₁ : A*a ≤ K) (h₂ : (A*a)^2 ≤ K)
    (hω : ∀ l ∈ support M, |ω l| ≤ A * Damping.Waits.freq R a l.1)
    (hδ : ∀ l ∈ support M, 0 ≤ δ l ∧ δ l ≤ |ω l| ∧ δ l ≤ U l.1) :
    Window (support M) β K T (err U R a (m/4)) (windowWeight a R M m)
      (fun l => ω l / Damping.Waits.freq R a (m/4))
      (fun l => δ l / Damping.Waits.freq R a (m/4)) := by
  let L := Damping.Waits.freq R a
  let j := m/4
  have hp (i : ℕ) : 0 < L i := freq_pos h.rpos h.apos i
  have hu (i : ℕ) : 1 ≤ L i := one_le_freq h.scale h.growth.le _
  have hb : 1 ≤ K := h.growth.le.trans hK
  have hk := zero_le_one.trans hb
  have hw (l : Label) (hs : l ∈ support M) :
      |ω l / L j| ≤ K + windowWeight a R M m l ∧
      (ω l / L j)^2 ≤ K + windowWeight a R M m l ∧
      δ l / L j ≤ err U R a j * (K + windowWeight a R M m l) := by
    rw [← sq_abs (ω l / L j), abs_div, abs_of_pos (hp j), err, div_mul_eq_mul_div]
    by_cases ha : l ∈ activeAt m
    · have hn : l ∉ passive M m := fun hl => (Finset.mem_sdiff.mp hl).2 ha
      rw [windowWeight, ite_eq_right hn, add_zero]
      have hle : l.1 ≤ j + 1 := by
        rcases mem_active_generation ha with he|he <;> change l.1 ≤ m/4+1 <;> omega
      have hf : |ω l| / L j ≤ A*a := by
        rw [div_le_iff₀ (hp _)]
        refine (hω _ hs).trans ((mul_le_mul_of_nonneg_left
          (freq_mono h.rpos.le h.growth.le hle) hA).trans_eq ?_)
        rw [freq_succ]
        unfold L
        ring
      refine ⟨hf.trans h₁, (pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (hp j).le) hf 2).trans h₂, ?_⟩
      apply div_le_div_of_nonneg_right _ (hp j).le
      refine (hδ _ hs).2.2.trans ((h.Umono hle).trans ((h.step j).trans ?_))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hK (zero_le_one.trans (h.one _))
    · have hn : l ∈ passive M m := Finset.mem_sdiff.mpr ⟨hs,ha⟩
      rw [windowWeight,ite_eq_left hn]
      have hf : |ω l| / L j ≤ L l.1 := by
        rw [div_le_iff₀ (hp j),mul_comm]
        exact (hω _ hs).trans (mul_le_mul_of_nonneg_right
          (hR.trans (le_freq h.rpos.le h.growth.le j)) (hp l.1).le)
      have hh : L l.1 ≤ L l.1 ^ 2 := by
        rw [sq]
        exact le_mul_of_one_le_right (hp _).le (hu _)
      refine ⟨hf.trans (hh.trans (le_add_of_nonneg_left hk)),
        (pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (hp j).le) hf 2).trans
          (le_add_of_nonneg_left hk), ?_⟩
      apply div_le_div_of_nonneg_right _ (hp j).le
      have hv : U l.1 ≤ L l.1 :=
        (le_add_of_nonneg_right (sq_nonneg _)).trans ((h.lower _).trans
          ((h.upper _).trans (h.long_le ht _)))
      exact ((hδ _ hs).2.2.trans (hv.trans (hh.trans (le_add_of_nonneg_left hk)))).trans
        (le_mul_of_one_le_left (add_nonneg hk (sq_nonneg _)) (h.one _))
  refine ⟨hb,hT,(h.errpos _).le,hβ,hβ',hl,?_,fun i hi => (hw i hi).1,
    fun i hi => (hw i hi).2.1,fun i hi => div_nonneg (hδ i hi).1 (hp j).le,
    ?_,fun i hi => (hw i hi).2.2⟩
  · intro i _
    unfold windowWeight
    split <;> positivity
  · intro i hi
    rw [abs_div, abs_of_pos (hp j)]
    exact div_le_div_of_nonneg_right (hδ i hi).2.1 (hp j).le

/-- A uniform bound on the second moment, obtained before choosing a
finite chain or a test point. -/
def SmallMoment (a R α K T : ℝ) (S : ℕ → ℝ) : Prop :=
  ∀ (B : Finset Label) (x v : Label → ℝ → ℝ),
    Bootstrap.PassiveSmall B Prod.fst α S x v 0 →
    boost K T * (ceiling K * Bootstrap.PhaseMoment B Prod.fst a R 2 x v 0) ≤ 1

open Filter in
theorem small_moment {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} (h : Family a 𝒰 𝒮 ℋ)
    {α : ℝ} (hα : 0 < α) (hK : 0 < K) (T : ℝ) :
    ∀ᶠ R : ℝ in atTop, SmallMoment a R α K T (𝒮 R) := by
  have hb : 0 < boost K T * ceiling K := by unfold boost ceiling; positivity
  filter_upwards [Bootstrap.moments (ι := Label) h hα 2 (inv_pos.mpr hb)] with R hR
  intro B x v hs
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hR B Prod.fst x v 0 hs) hb.le).trans_eq
    (mul_inv_cancel₀ hb.ne')

namespace Clock

variable {σ : Type} {p : ℕ} [NeZero p] {c : Clock σ p M}
    {α : ℝ} {ε : ℕ → ℝ} {z : c.Path} {r : Run}

theorem Launched.window (h : c.Launched a R β ω δ ε z r)
    (hz : c.Matches z) (hsmall : c.Small α z)
    (hw : Schedule a R U c.short c.long) (ht : total a R U c.long ≤ 1)
    (hβ : 0 < β) (hβ' : β ≤ K) (hl : 1 ≤ K*β)
    (hK : a ≤ K) (hA : 0 ≤ A) (hR : A ≤ R) (h₁ : A*a ≤ K) (h₂ : (A*a)^2 ≤ K)
    (hω : ∀ l ∈ support M, |ω l| ≤ A * Damping.Waits.freq R a l.1)
    (hδ : ∀ l ∈ support M, 0 ≤ δ l ∧ δ l ≤ |ω l| ∧ δ l ≤ U l.1)
    (hc : SmallMoment a R α K T c.short)
    {s : ℕ} (hs : s < c.N) (he : energy (support M) β (r.x s) (r.v s) 0 ≤ K)
    {D : ℝ} (hd : 0 ≤ D) (hd' : D ≤ r.T s) (hT : D ≤ T) :
    Bounded (support M) β K D (radius a R U c.short c.long c.out s)
      (windowWeight a R M (c.owner s)) (fun l => ω l / c.unit a R s)
      (c.drag a R δ s) (r.x s) (r.v s) := by
  have hi := c.owner_mem s
  have hm : c.owner s < M := c.strict.lt_iff_lt.mp (hi.1.trans_lt hs)
  have hp := c.passive_start h hz hsmall hm (Finset.mem_Ico.mpr hi)
  let B := passive M (c.owner s)
  have h₀ : 0 < K := hw.apos.trans_le hK
  have hx : boost K D ≤ boost K T := by
    unfold boost
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hT (by positivity))) (by norm_num)
  have hb := spectral_window (m := c.owner s) hw ht hβ hβ' hl hd hK hA hR h₁ h₂ hω hδ
  have hsol := (h s hs).1.mono (Set.Icc_subset_Icc_right hd')
  have hdg : c.drag a R δ s = fun l => δ l / c.unit a R s := rfl
  simp only [hdg, radius, unit, nodeGen_of_edge _ _ _ hi.1 hi.2] at hsol ⊢
  refine Bootstrap.bounded hb hsol he (B := B) (l := Prod.fst) (a := a) (R := R)
    Finset.sdiff_subset ?_ ?_ le_rfl ?_
  · intro i _ hn
    exact ite_eq_right hn
  · intro i hi
    exact (ite_eq_left hi).le
  · refine (mul_le_mul_of_nonneg_right hx ?_).trans (hc B _ _ hp)
    exact mul_nonneg (h₀.le.trans (ceiling_ge h₀.le))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))

end Clock
end Kirchhoff.Unified.Stage.Restore
