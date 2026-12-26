module

public import Damping.ArcsFinite
public import Damping.ArcsInitial
public import Damping.ArcsActive

@[expose] public section

/-!
# Freezing the passive shift and the active energy

An ideal arc starts with exactly the active pairs of the actual arc
and coefficient offset β + X(0). Its energy is consequently the second
coordinate of the parameter q. The comparison does not assume small
damping on high passive labels separately from the moment estimates.
-/

noncomputable section

namespace Damping.Arcs

open Set

variable {ι : Type*} {I A B : Finset ι} {W ρ η d : ι → ℝ}
  {β H T r b D S τ σ m a : ℝ} {x v y w : ι → ℝ → ℝ}

theorem Bounded.active (h : Bounded I β H T r W ρ d x v)
    (hA : A ⊆ I) (hc : A.card ≤ 3) (hρ : ∀ i ∈ A, |ρ i| ≤ H) :
    Active A (ceiling H) T ρ d (stiffness I β x) x v := by
  have hh := ceiling_ge h.toWindow.pos.le
  exact ⟨h.signals.subset hA, hc, fun i hi => (hρ i hi).trans hh,
    fun i hi => (h.shear i (hA hi)).trans ((hρ i hi).trans hh),
    fun _ hi => (h.amp_le (hA hi) (left_mem_Icc.mpr h.time)).trans hh⟩

theorem Bounded.ideal_active (h : Bounded A b H T 0 0 η 0 y w) (hc : A.card ≤ 3) :
    Active A (ceiling H) T η 0 (stiffness A b y) y w :=
  h.active (Finset.Subset.refl A) hc (by simpa only [Pi.zero_apply, add_zero] using h.freq)

theorem ideal_aligned {β' : ℝ} (hb : |β - β'| ≤ a)
    (he : 0 ≤ a) (hxy : ∀ i ∈ A, deviation x v y w i ≤ a) (ρ : ι → ℝ) (T : ℝ) :
    Aligned A T a ρ 0 ρ 0 (stiffness A β x) (stiffness A β' y) x v y w := by
  refine ⟨he, fun _ _ => by simpa using he, fun _ _ => by simpa using he, hxy, ?_⟩
  intro t _
  simpa only [stiffness, add_sub_cancel_right] using hb

variable [DecidableEq ι]

def freezeFactor (H T : ℝ) := 1 + H ^ 2 * T

theorem freezeFactor_ge (H : ℝ) (hT : 0 ≤ T) : 1 ≤ freezeFactor H T :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hT)


theorem Bounded.offset (h : Bounded (B ∪ A) β H T r W ρ d x v)
    (hBA : Disjoint B A) (hρ : ∀ i ∈ B, |ρ i| ≤ H * r * W i)
    (b : ℝ) (y : ι → ℝ → ℝ) {u : ℝ} (hu : u ∈ Icc 0 T) :
    |(stiffness (B ∪ A) β x u - mass A x u) - (stiffness A b y u - mass A y u)| ≤
      |stiffness B β x 0 - b| + H ^ 2 * T * r := by
  have hx := h.X_change Finset.subset_union_left hρ hu (left_mem_Icc.mpr h.time)
  rw [sub_zero, abs_of_nonneg hu.1] at hx
  have hxl : |mass B x u - mass B x 0| ≤ H ^ 2 * T * r :=
    hx.trans ((mul_le_mul_of_nonneg_left hu.2
      (mul_nonneg (sq_nonneg _) h.scale)).trans_eq (by ring))
  rw [stiffness, stiffness, mass_union hBA, ← add_assoc, add_sub_cancel_right,
    add_sub_cancel_right]
  exact (abs_sub_le _ (stiffness B β x 0) _).trans (by
    rw [add_comm, stiffness, add_sub_add_left_eq_sub]
    exact add_le_add le_rfl hxl)

theorem Bounded.freeze_aligned (h : Bounded (B ∪ A) β H T r W ρ d x v)
    (hBA : Disjoint B A) (hρ : ∀ i ∈ B, |ρ i| ≤ H * r * W i)
    (ha : ∀ i ∈ A, |ρ i - η i| ≤ r) (hd : ∀ i ∈ A, d i ≤ r)
    (hs : ∀ i ∈ A, y i 0 = x i 0 ∧ w i 0 = v i 0) :
    Aligned A T (freezeFactor H T * r) ρ d η 0
      (stiffness (B ∪ A) β x) (stiffness A (stiffness B β x 0) y) x v y w := by
  have hr := le_mul_of_one_le_left h.scale (freezeFactor_ge H h.time)
  have h₀ := h.scale.trans hr
  refine ⟨h₀, fun i hi => (ha i hi).trans hr, ?_, ?_, ?_⟩
  · intro i hi
    rw [Pi.zero_apply, sub_zero, abs_of_nonneg (h.damp i (Finset.subset_union_right hi))]
    exact (hd i hi).trans hr
  · intro i hi
    simp [deviation, amp_eq, (hs i hi).1, (hs i hi).2, h₀]
  · intro u hu
    refine (h.offset hBA hρ _ _ hu).trans ?_
    rw [sub_self, abs_zero, zero_add, freezeFactor, add_mul, one_mul]
    exact le_add_of_nonneg_left h.scale


/-- Freeze at q of the *current* state. The comparison coefficient
uses the full passive shift at entry. -/
theorem Bounded.frozen (h : Bounded (B ∪ A) β H T r W ρ d x v)
    (hBA : Disjoint B A) (hc : A.card ≤ 3) (hβ : stiffness B β x 0 ≤ H)
    (hρ : ∀ i ∈ B, |ρ i| ≤ H * r * W i) (hρA : ∀ i ∈ A, |ρ i| ≤ H)
    (ha : ∀ i ∈ A, |ρ i - η i| ≤ r) (hd : ∀ i ∈ A, d i ≤ r)
    (hη : ∀ i ∈ A, |η i| ≤ H) (hη₂ : ∀ i ∈ A, η i ^ 2 ≤ H) :
    ∃ y w, (∀ i ∈ A, y i 0 = x i 0 ∧ w i 0 = v i 0) ∧
      Bounded A (stiffness B β x 0) H T 0 0 η 0 y w ∧
      energy A (stiffness B β x 0) y w 0 = activeEnergy (B ∪ A) B β x v 0 ∧
      Active A (ceiling H) T ρ d (stiffness (B ∪ A) β x) x v ∧
      Active A (ceiling H) T η 0 (stiffness A (stiffness B β x 0) y) y w ∧
      Aligned A T (freezeFactor H T * r) ρ d η 0
        (stiffness (B ∪ A) β x) (stiffness A (stiffness B β x 0) y) x v y w := by
  have hb := h.beta.trans_le (stiffness_ge B β x 0)
  have hk := h.lower.trans
    (mul_le_mul_of_nonneg_left (stiffness_ge B β x 0) h.toWindow.pos.le)
  have he : energy A (stiffness B β x 0) x v 0 ≤ H := by
    rw [← activeEnergy_eq hBA, activeEnergy]
    have hp : 0 ≤ potential β (mass B x 0) :=
      add_nonneg (mul_nonneg h.beta.le (mass_nonneg _ _ _))
        (div_nonneg (sq_nonneg _) (by norm_num))
    exact (sub_le_self _ hp).trans
      ((sub_le_self _ (mass_nonneg _ _ _)).trans h.initial)
  obtain ⟨y,w,h₀,h'⟩ := ideal_exists h.one h.time hb hβ hk hη hη₂ he
  refine ⟨y,w,h₀,h',?_,h.active Finset.subset_union_right hc hρA, h'.ideal_active hc,
    h.freeze_aligned hBA hρ ha hd h₀⟩
  have hx : mass A y 0 = mass A x 0 :=
    Finset.sum_congr rfl fun i hi => by rw [(h₀ i hi).1]
  have hv : mass A w 0 = mass A v 0 :=
    Finset.sum_congr rfl fun i hi => by rw [(h₀ i hi).2]
  rw [activeEnergy_eq hBA, energy, hx, hv]
  rfl

/-- More generally one can compare directly with the fixed reference.
The root estimates of ArcsLift supply the active input error. -/
theorem Bounded.reference_aligned (h : Bounded (B ∪ A) β H T r W ρ d x v)
    (hBA : Disjoint B A) (hρ : ∀ i ∈ B, |ρ i| ≤ H * r * W i)
    (ha : ∀ i ∈ A, |ρ i - η i| ≤ r) (hd : ∀ i ∈ A, d i ≤ r)
    (ha₀ : 0 ≤ a) (hs : ∀ i ∈ A, deviation x v y w i ≤ a) (b : ℝ) :
    Aligned A T (a + |stiffness B β x 0 - b| + freezeFactor H T * r) ρ d η 0
      (stiffness (B ∪ A) β x) (stiffness A b y) x v y w := by
  have hr := le_mul_of_one_le_left h.scale (freezeFactor_ge H h.time)
  have h₀ := h.scale.trans hr
  have hh := hr.trans (le_add_of_nonneg_left (add_nonneg ha₀ (abs_nonneg
    (stiffness B β x 0 - b))))
  refine ⟨h.scale.trans hh, fun i hi => (ha i hi).trans hh, ?_, ?_, ?_⟩
  · intro i hi
    rw [Pi.zero_apply, sub_zero, abs_of_nonneg (h.damp i (Finset.subset_union_right hi))]
    exact (hd i hi).trans hh
  · intro i hi
    exact (hs i hi).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
      (le_add_of_nonneg_right h₀))
  · intro u hu
    refine (h.offset hBA hρ _ _ hu).trans ?_
    unfold freezeFactor
    linarith only [h.scale, ha₀]

end Damping.Arcs
