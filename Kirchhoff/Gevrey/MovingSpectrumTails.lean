module

public import Kirchhoff.Gevrey.MovingSpectrumHalf

@[expose] public section

/-!
# A common exponential estimate for shifted matches

When the two indices no longer agree, both are deep in one connecting
tail. The cost from the change of nominal index decays exponentially
in the shorter depth, independently of the shift size.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MovingSpectrum

open Cascade Filter MovingProduct

variable {d : HalfStay.Data} {C δ D ν : ℝ} {H G : Half} {j k m : ℕ}

structure Tails (d : HalfStay.Data) (ν D : ℝ) : Prop where
  rate : 0 < ν
  one : 1 ≤ D
  decay : ∀ j : ℕ, ‖d.A j - d.target‖ ≤ D * Real.exp (-ν * j)

theorem tails_eventually (hd : HalfStay.Valid d) : ∀ᶠ c : ℝ in atTop, Tails d c⁻¹ c := by
  obtain ⟨B,q,hB,hq,hq',he⟩ := hd.tail
  let r := (q+1) / 2
  have hr : 0 < r := by unfold r; linarith
  have hr' : r < 1 := by unfold r; linarith
  have hqr : q ≤ r := by unfold r; linarith
  have hν := neg_pos.mpr (Real.log_neg hr hr')
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (-Real.log r)⁻¹] with c hbc hc hc'
  have hp := zero_lt_one.trans_le hc
  have hlog : Real.log r ≤ -c⁻¹ := by linarith [(inv_le_comm₀ hp hν).mpr hc']
  refine ⟨inv_pos.mpr hp,hc,fun j => (he j).trans ?_⟩
  have hexp : r^j ≤ Real.exp (-c⁻¹ * j) := by
    rw [mul_comm, ← Real.exp_log hr, ← Real.exp_natCast_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j))
  exact mul_le_mul hbc ((pow_le_pow_left₀ hq hqr j).trans hexp) (by positivity) hp.le

theorem tails_uniform {p : HalfStay.Route} {K : ℕ} (h : p.Returns K)
    (hs : (p.recorded K).Finite) :
    ∃ ν D : ℝ, 0 < ν ∧ 1 ≤ D ∧ ∀ d ∈ p.recorded K, Tails d ν D := by
  have he : ∀ᶠ c : ℝ in atTop, ∀ d ∈ p.recorded K, Tails d c⁻¹ c :=
    (eventually_all_finite hs).mpr fun _ hd => tails_eventually (h.mem hd)
  obtain ⟨c,hc,hp⟩ := ((eventually_ge_atTop (1:ℝ)).and he).exists
  exact ⟨c⁻¹,c,inv_pos.mpr (zero_lt_one.trans_le hc),hc,hp⟩

theorem Tails.shift (h : Tails d ν D) {r : ℝ}
    (hm : j = k ∨ r ≤ (j:ℝ) ∧ r ≤ (k:ℝ)) :
    ‖d.A j - d.A k‖ ≤ 2*D * Real.exp (-ν * r) := by
  have hp := zero_le_one.trans h.one
  rcases hm with rfl | ⟨hj,hk⟩
  · rw [sub_self,norm_zero]; positivity
  have hc (i : ℕ) (hi : r ≤ (i:ℝ)) : ‖d.A i - d.target‖ ≤ D * Real.exp (-ν * r) :=
    (h.decay i).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hi (neg_nonpos.mpr h.rate.le))) hp)
  have he := norm_sub_le_norm_sub_add_norm_sub (d.A j) d.target (d.A k)
  rw [norm_sub_rev d.target (d.A k)] at he
  exact he.trans ((add_le_add (hc j hj) (hc k hk)).trans_eq (by ring))

theorem Tails.deep (h : Tails d ν D) (hm : j = k ∨ m ≤ j ∧ m ≤ k) :
    ‖d.A j - d.A k‖ ≤ 2*D * Real.exp (-ν * m) := by
  apply h.shift
  simpa only [Nat.cast_le] using hm

theorem Tails.middle (h : Tails d ν D) (hm : j = k ∨ m ≤ 3 * j ∧ m ≤ 3 * k) :
    ‖d.A j - d.A k‖ ≤ 2*D * Real.exp (-(ν / 3) * m) := by
  rw [show -(ν / 3) * m = -ν * (m / 3 : ℝ) by ring]
  apply h.shift
  rcases hm with he | ⟨hj,hk⟩
  · exact Or.inl he
  right
  constructor <;> rw [div_le_iff₀' (by norm_num : (0:ℝ) < 3)] <;> exact_mod_cast ‹_›

theorem Samples.half_angle_deep (h : Samples d δ C) (ht : Tails d ν D)
    (hj : j < H.count) (hk : k < G.count)
    (ha : ‖H.A j - d.A j‖ ≤ δ) (hb : ‖G.A k - d.A k‖ ≤ δ)
    (hm : j = k ∨ m ≤ j ∧ m ≤ k) :
    |Elliptic.angle (H.W d j) - Elliptic.angle (G.W d k)| ≤
      C * (‖H.A j-G.A k‖ + 2*D * Real.exp (-ν * m)) :=
  (h.half_angle hj hk ha hb).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (ht.deep hm)) (zero_le_one.trans h.one))

theorem Samples.half_angle_middle (h : Samples d δ C) (ht : Tails d ν D)
    (hj : j < H.count) (hk : k < G.count)
    (ha : ‖H.A j - d.A j‖ ≤ δ) (hb : ‖G.A k - d.A k‖ ≤ δ)
    (hm : j = k ∨ m ≤ 3 * j ∧ m ≤ 3 * k) :
    |Elliptic.angle (H.W d j) - Elliptic.angle (G.W d k)| ≤
      C * (‖H.A j-G.A k‖ + 2*D * Real.exp (-(ν / 3) * m)) :=
  (h.half_angle hj hk ha hb).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (ht.middle hm)) (zero_le_one.trans h.one))

end Kirchhoff.Gevrey.MovingSpectrum
