module

public import Damping.TerminalFamily
public import Damping.Friction

@[expose] public section

/-!
# Support, uniqueness and the terminal obstruction

Every absent sine frequency stays absent. Damping is assumed nonnegative
only at integral frequencies for the comparison with competing solutions.
The obstruction is in the strong solution class of the string.
-/

noncomputable section
namespace Damping.Terminal.FamilySolution

open Kirchhoff Kirchhoff.Cascade Damping.String Set MeasureTheory

variable {a L R A μ C T c : ℝ} {ω : Label → ℕ} {H : ℕ → ℝ}
    {g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : FamilySolution ω R a L A μ C H g T c u)

include h

theorem support (hg : ∀ n : ℕ, 0 ≤ g n) {t : ℝ} (ht : t ∈ Ico 0 T)
    (n : ℕ) (hn : n ∉ Set.range ω) :
    sineCoefficient (u t) n = 0 ∧ sineCoefficient (velocity u t) n = 0 := by
  cases n with
  | zero => exact ⟨sineCoefficient_zero _,sineCoefficient_zero _⟩
  | succ n =>
    obtain ⟨X,Y,hxy,hs,_⟩ := h.modal
    obtain ⟨hX,hY⟩ := hxy t ht
    rw [hX,hY]
    obtain ⟨hx,hy⟩ := h.data.outside _ hn
    obtain ⟨hc,K,hK,hL⟩ := hs.stiffness_control t ht
    have he := hs.growth hg hK ht.2 hc hL (right_mem_Icc.mpr ht.1) (n+1)
    simp only [hx,hy,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,zero_mul] at he
    have hv : Y t (n+1) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm ((le_add_of_nonneg_right (sq_nonneg _)).trans he)
        (sq_nonneg _))
    have hu : ((n+1 : ℕ) : ℝ) * X t (n+1) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm ((le_add_of_nonneg_left (sq_nonneg _)).trans he)
        (sq_nonneg _))
    exact ⟨(mul_eq_zero.mp hu).resolve_left (by positivity),hv⟩

theorem agree (hg : ∀ n : ℕ, 0 ≤ g n)
    {J : Set ℝ} (hJ : J.OrdConnected) {x y : ℝ → ℕ → ℝ}
    (hw : Solves g J (sineCoefficient (u 0)) (sineCoefficient (velocity u 0)) x y)
    {t : ℝ} (ht : t ∈ Ico 0 T ∩ J) :
    sineCoefficient (u t) = x t ∧ sineCoefficient (velocity u t) = y t := by
  obtain ⟨X,Y,hxy,hs,_⟩ := h.modal
  have hq := Measure.ae_count_iff.mp (hs.2.2.unique hw.2.2 (measurable_of_countable _)
    Nat.cast_nonneg hg Friction.string_lipschitz.locallyLipschitz.locallyLipschitzOn
    zero_lt_one (fun _ h' => le_add_of_nonneg_right h') ordConnected_Ico hJ)
  obtain ⟨hx,hy⟩ := hxy t ht.1
  exact ⟨hx.trans (funext fun n => (hq n t ht ht.1.1).1),
    hy.trans (funext fun n => (hq n t ht ht.1.1).2)⟩

theorem no_extension (hg : ∀ n : ℕ, 0 ≤ g n)
    {J : Set ℝ} (hJ : J.OrdConnected) (ht : T ∈ J) :
    ¬ ∃ x y, Solves g J (sineCoefficient (u 0)) (sineCoefficient (velocity u 0)) x y := by
  obtain ⟨X,Y,_,hs,_,hb⟩ := h.modal
  exact Friction.no_extension hg hs hb hJ ht

end Damping.Terminal.FamilySolution
