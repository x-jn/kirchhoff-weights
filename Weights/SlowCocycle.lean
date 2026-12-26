module

public import Weights.SlowPassive

@[expose] public section

/-! Concatenating the physical transfer in the moving basis. -/

noncomputable section

namespace Kirchhoff.Weights.WordTransfer

open Modal Hyperbolic

variable {ι : Type*} [Fintype ι] {i : ι} {z : State ι} {e : ι → ℝ}
  (β : ℝ) (h : ι → ℝ) (δ : ℝ)

omit [Fintype ι] in
theorem mode_reflect (e : ι → ℝ) (z : State ι) (i : ι) :
    mode i (reflectPairs e z) = e i • mode i z := rfl

theorem asMatrix_reflect (he : ∀ i, e i ^ 2 = 1) (z : State ι) (i : ι) (t : ℝ) :
    asMatrix β h (reflectPairs e z) i δ t = asMatrix β h z i δ t := by
  rw [asMatrix, flow_reflect he, passiveTransfer_reflect he, mode_reflect, mode_reflect]
  exact moving_sign (he i) (passiveTransfer_area _ _ _ _ _) _ _

theorem asMatrix_zero (hz : mode i z ≠ 0) :
    asMatrix β h z i δ 0 = id := by
  funext u
  simp [asMatrix, moving, read_write hz]

theorem asMatrix_add (hz : mode i z ≠ 0) (t u : ℝ) :
    asMatrix β h z i δ (t+u) =
      asMatrix β h (flow β h z t) i δ u ∘ asMatrix β h z i δ t := by
  unfold asMatrix
  rw [flow_add, passiveTransfer_add, moving_mul (mode_ne hz β h t)]
  rfl

/-- Matrix from time t to time u in the continuously transported physical frame. -/
def segment (β : ℝ) (h : ι → ℝ) (z : State ι) (i : ι) (δ t u : ℝ) : End :=
  asMatrix β h (flow β h z t) i δ (u-t)

theorem segment_refl (hz : mode i z ≠ 0) (t : ℝ) :
    segment β h z i δ t t = id := by
  rw [segment, sub_self, asMatrix_zero β h δ (mode_ne hz β h t)]

theorem segment_area (hz : mode i z ≠ 0) (t u : ℝ) :
    Area (segment β h z i δ t u) :=
  asMatrix_area (mode_ne hz β h t) β h δ _

theorem segment_mul (hz : mode i z ≠ 0) (t u v : ℝ) :
    segment β h z i δ u v ∘ segment β h z i δ t u = segment β h z i δ t v := by
  have he := asMatrix_add β h δ (mode_ne hz β h t) (u-t) (v-u)
  rw [← flow_add, show t + (u-t) = u by ring, show (u-t) + (v-u) = v-t by ring] at he
  exact he.symm

theorem segment_apply (hz : mode i z ≠ 0) (t u : ℝ) (v : Plane) :
    segment β h z i δ t u
      (read (mode i (flow β h z t)) (passiveTransfer β h z ((1+δ)*h i) t v)) =
      read (mode i (flow β h z u)) (passiveTransfer β h z ((1+δ)*h i) u v) := by
  rw [segment, asMatrix, moving, write_read (mode_ne hz β h t), ← flow_add, show t + (u-t) = u by ring]
  have he := passiveTransfer_add β h z ((1+δ)*h i) t (u-t)
  rw [show t + (u-t) = u by ring] at he
  rw [he]
  rfl

theorem column_ne {v : Plane} (hv : v ≠ 0) (z : State ι) (ρ t : ℝ) :
    passiveTransfer β h z ρ t v ≠ 0 := by
  intro hc
  have he := passiveTransfer_add β h z ρ t (-t)
  rw [add_neg_cancel, passiveTransfer_zero] at he
  have hh := DFunLike.congr_fun he v
  rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, hc, map_zero] at hh
  exact hv hh

theorem signed_square (hz : mode i z ≠ 0) (he : ∀ i, e i ^ 2 = 1) {T : ℝ}
    (hp : flow β h z T = reflectPairs e z) :
    tr (passiveTransfer β h z ((1+δ)*h i) (2*T)) =
      tr (segment β h z i δ 0 T ∘ segment β h z i δ 0 T) := by
  have hd : flow β h z (2*T) = z := by
    rw [two_mul, flow_add, hp, flow_reflect he, hp, reflect_involution he]
  have hm := moving_trace hz (passiveTransfer_area β h z ((1+δ)*h i) (2*T))
  have hm' : tr (asMatrix β h z i δ (2*T)) =
      tr (passiveTransfer β h z ((1+δ)*h i) (2*T)) := by
    rw [asMatrix, hd]
    exact hm
  rw [← hm', two_mul, asMatrix_add β h δ hz, hp, asMatrix_reflect β h δ he, segment,
    flow_zero, sub_zero]

end Kirchhoff.Weights.WordTransfer
