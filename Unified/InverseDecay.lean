module

public import Unified.InverseBoundary
public import Unified.StageMoments
public import Unified.StageItinerary

@[expose] public section

/-!
# The actual truncated endpoints

The distance from each external endpoint to the cut is bounded below
by the short wait at the generation of that very endpoint. This
remains true at the change of generation. The tail is then small
relative to the product of the pure node radius and the spatial
weight. On the new switch the extension weight is at least that large.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade.UniformInverse Weights.Inverse Damping.Waits Filter Real
open Cascade.Directions (asPair)
open Kirchhoff.Unified.Stage.Passive (Slot)

variable {ι : Type} {Y : ι → Type} {N M K W : ℕ} {a R α μ η : ℝ}
    {S U H : ℕ → ℝ} {p : ℕ → ℕ} {kind : Fin N → ι} {I : ∀ k, Y k}

/-- The radius uses the index after the generation change at the
right endpoint. -/
def Truncation (a R α μ η : ℝ) (U S : ℕ → ℝ) : Prop :=
  ∀ j, exp (-(μ-α)*S j) ≤ η * err U R a j

theorem Family.truncation {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} (h : Family a 𝒰 𝒮 ℋ)
    (hμ : α < μ) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, Truncation a R α μ η (𝒰 R) (𝒮 R) := by
  have h₁ := h.moment_le (show 0 < 4*(μ-α) by linarith) 1 one_pos
  filter_upwards [h₁,h.schedules,eventually_ge_atTop η⁻¹] with R hm hr he j
  have hf := freq_pos hr.rpos hr.apos j
  have hh : η⁻¹ ≤ Damping.Waits.freq R a j := he.trans
    (le_mul_of_one_le_right hr.rpos.le (one_le_pow₀ hr.growth.le))
  have ht : (Damping.Waits.freq R a j)⁻¹ ≤ η := (inv_anti₀ (inv_pos.mpr hη) hh).trans_eq (inv_inv _)
  have hg := hm j
  rw [moment,pow_one,Real.rpow_one,cutoff,
    show -(4*(μ-α)) * 𝒮 R j / 4 = -(μ-α) * 𝒮 R j by ring] at hg
  rw [err,← mul_div_assoc,le_div_iff₀ hf,mul_comm]
  exact (hg.trans ht).trans (le_mul_of_one_le_right hη.le (hr.one _))

namespace Passive.Slot

abbrev markIndex {m : Layout ι (Fin N)} (i : Slot m I) :=
  if i.future then i.edge.val+1 else i.edge.val

variable (i : Slot (layout kind S H p) I)

theorem inner_eq : i.inner = middle S H p i.markIndex := by
  have h := layout_fits kind S H p
  rw [inner,time,markIndex]
  split
  · exact h.node_last_eq _
  · exact (node_first _ _).trans (h.start_eq _)

theorem short_le (h : Schedule a R U S H) (hp : Allowed S H W p) :
    S (i.markIndex/4) ≤ Profile.distance i.time.val := by
  have hw := (incoming_bounds h.Sle h.Smono h.Hmono h.upper
    (j := i.markIndex/4) (m := i.markIndex) (by omega) (by omega)).1
  refine hw.trans ?_
  rw [time,markIndex]
  split
  · change (incoming S H (i.edge.val+1) : ℝ) ≤
      Profile.distance ((incoming S H (i.edge.val+1):ℤ)+1)
    rw [Profile.distance,ite_eq_right (by omega : ¬ (incoming S H (i.edge.val+1) : ℤ)+1 ≤ 0)]
    simp
  · change (incoming S H i.edge.val : ℝ) ≤ Profile.distance (-(p i.edge.val:ℤ))
    rw [Profile.distance,ite_eq_left (by omega : -(p i.edge.val:ℤ) ≤ 0)]
    simpa using (Nat.cast_le (α := ℝ)).mpr (hp i.edge.val).1

theorem decay (h : Schedule a R U S H) (hp : Allowed S H W p)
    (hμ : α < μ) (hr : Truncation a R α μ η U S) :
    i.scale μ ≤ η * radius a R U S H p i.inner * i.scale α := by
  have he := hμ.le
  rw [scale,scale,show -μ * Profile.distance i.time.val =
    -(μ-α) * Profile.distance i.time.val + -α * Profile.distance i.time.val by ring,exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rw [radius,i.inner_eq,nodeGen_middle]
  exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (i.short_le h hp)
    (neg_nonpos.mpr (sub_nonneg.mpr he)))).trans (hr _)


theorem new_weight (hM : M ≤ i.edge.val) :
    radius a R U S H p i.inner ≤ weight a R α U S H p K M i.inner := by
  apply Damping.Extension.radius_le_weight _ (delta_pos ..).le
  rw [i.inner_eq]
  apply middle_mono
  unfold markIndex
  split <;> omega

variable {P Q : Cascade.Trial.Active.Periods Y}
    {T : Bands (layout kind S H p) Y} {X : (layout kind S H p).States Y} {L B w : ℝ}

theorem fresh (h : Schedule a R U S H) (hp : Allowed S H W p)
    (hμ : α < μ) (hr : Truncation a R α μ η U S)
    (hL : 0 ≤ L) (hB : L * η ≤ B)
    (hx : ‖asPair.symm (i.active X)‖ ≤ L * i.scale μ)
    (hw : radius a R U S H p i.inner ≤ w) :
    ∃ r : ℝ, ‖asPair.symm (i.active X)‖ ≤ B * r * i.scale α ∧
      i.Reference P Q T X r w := by
  refine ⟨_,?_,Or.inl hw⟩
  refine (hx.trans (mul_le_mul_of_nonneg_left (i.decay h hp hμ hr) hL)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB
    (h.radius_pos _ _).le) (exp_pos _).le

end Passive.Slot
end Kirchhoff.Unified.Stage
