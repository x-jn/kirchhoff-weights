module

public import Unified.StageLossTail
public import Unified.StageLossModel

@[expose] public section

/-!
# A true stop against the reference charge on the appended edge

The comparison is made on the common interval. On each remaining
piece only the size of the rate is used. Thus no ideal period has
to be extended past its terminal mark.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Loss

open Damping.Arcs Cascade Finset Damping.Waits Real

section

open Set
variable {ι : Type*} {I : Finset ι} {v w : ι → ℝ → ℝ} {d : ι → ℝ}
    {q U e D D' T : ℝ}

/-- The signed cut and the forecast can differ by a reflection of
the high mode. The rate is exactly invariant under this reflection. -/
theorem core_abs (hq : 0 ≤ q) (hU : 0 ≤ U) (he : 0 ≤ e)
    (hd : ∀ i ∈ I, 0 ≤ d i ∧ d i ≤ q*U)
    (hD : D ∈ Icc 0 T) (hD' : D' ∈ Icc 0 T) (hdur : |D-D'| ≤ e)
    (hf : ContinuousOn (rate I d v) (Icc 0 D)) (hg : ContinuousOn (rate I d w) (Icc 0 D'))
    (hv : ∀ t ∈ Icc 0 D, ∑ i ∈ I, |v i t| ≤ U)
    (hw : ∀ t ∈ Icc 0 D', ∑ i ∈ I, |w i t| ≤ U)
    (hvw : ∀ t, t ∈ Icc 0 D → t ∈ Icc 0 D' → ∀ i ∈ I, abs (|v i t| - |w i t|) ≤ e) :
    |loss I d v 0 D-loss I d w 0 D'| ≤ gain U T * q * e := by
  have hv' : rate I d (fun i s => |v i s|) = rate I d v := by
    funext t
    simp only [rate,sq_abs]
  have hw' : rate I d (fun i s => |w i s|) = rate I d w := by
    funext t
    simp only [rate,sq_abs]
  have h := core (v := fun i s => |v i s|) (w := fun i s => |w i s|)
    hq hU he hd hD hD' hdur (hv'.symm ▸ hf) (hw'.symm ▸ hg)
    (by simpa only [abs_abs] using hv) (by simpa only [abs_abs] using hw) hvw
  simpa only [loss,hv',hw'] using h

theorem magnitudes (v w : ℝ) : abs (|v| - |w|) ≤ |v-w| := by
  rw [abs_le]
  exact ⟨by linarith only [abs_sub_abs_le_abs_sub w v,abs_sub_comm v w],
    abs_sub_abs_le_abs_sub v w⟩

end

structure New (M : ℕ) where
  b : Forecast.Scale Label
  p : Forecast.Orbit Label
  s : Forecast.State Label
  J : Finset Label
  x : Label → ℝ → ℝ
  v : Label → ℝ → ℝ
  D : ℝ
  H : ℝ
  arc : IsArc ((activeAt M ∪ b.old) ∪ J) b.β b.ρ b.d x v (Set.Icc 0 D)
  regular : p.Regular H
  covered : p.active ⊆ activeAt M
  apart : Disjoint (activeAt M) b.old
  disjoint : Disjoint (activeAt M ∪ b.old) J

namespace New

variable {M : ℕ} {a R U T q α e : ℝ} {S : ℕ → ℝ} {F : Finset ℕ}
  (b : New M)

def actual := loss ((activeAt M ∪ b.b.old) ∪ b.J) b.b.d b.v 0 b.D
def reference := Forecast.charge b.b b.p b.s

structure Speeds (U T α : ℝ) (S : ℕ → ℝ) : Prop where
  bound : b.H ≤ U^2
  duration : b.D ∈ Set.Icc 0 T
  period : b.p.duration ∈ Set.Icc 0 T
  active : ∀ t ∈ Set.Icc 0 b.D, ∀ i ∈ activeAt M, |b.v i t| ≤ U
  passive : ∀ t ∈ Set.Icc 0 b.D, ∀ i ∈ b.b.old ∪ b.J,
    |b.v i t| ≤ U * cutoff α S i.1
  trace : ∀ t ∈ Set.Icc 0 b.p.duration, ∀ i ∈ b.b.old,
    |Forecast.passiveV b.b b.p b.s i t| ≤ U * cutoff α S i.1

structure Near (e : ℝ) : Prop where
  stop : |b.D-b.p.duration| ≤ e
  compare : ∀ t, t ∈ Set.Icc 0 b.D → t ∈ Set.Icc 0 b.p.duration →
    ∀ i ∈ activeAt M ∪ b.b.old, abs (|b.v i t| - |modelV b.b b.p b.s i t|) ≤ e

structure Rates (a R q U : ℝ) : Prop where
  main : ∀ i ∈ activeAt M ∪ b.b.old, 0 ≤ b.b.d i ∧ b.b.d i ≤ q*(6*U)
  recent : ∀ i ∈ b.J, 0 ≤ b.b.d i ∧ b.b.d i ≤ (freq R a (M/4))⁻¹ * freq R a i.1

theorem active_bound (hU : 0 ≤ U) (h : b.Speeds U T α S)
    {t : ℝ} (ht : t ∈ Set.Icc 0 b.p.duration) (i : Label) (hi : i ∈ activeAt M) :
    |modelV b.b b.p b.s i t| ≤ U := by
  by_cases hp : i ∈ b.p.active
  · rw [modelV,ite_eq_left hp]
    have hs : b.p.v i t ^ 2 ≤ mass b.p.active b.p.v t :=
      single_le_sum (f := fun j => b.p.v j t ^ 2) (fun _ _ => sq_nonneg _) hp
    exact le_of_sq_le_sq ((sq_abs _).trans_le
      (hs.trans ((b.regular.kinetic t ht).trans h.bound))) hU
  rw [modelV,ite_eq_right hp,ite_eq_right (Finset.disjoint_left.mp b.apart hi)]
  exact (abs_zero).trans_le hU

theorem compare (hR : 0 < R) (ha : 0 < a) (hU : 0 ≤ U) (hq : 0 ≤ q)
    (hF : ∀ i ∈ b.J, i.1 ∈ F)
    (hε : ∑ l ∈ b.b.old.image Prod.fst, cutoff α S l ≤ 1)
    (hd : b.Rates a R q U) (h : b.Speeds U T α S) (hv : b.Near e) :
    |b.actual - b.reference| ≤ gain (6*U) T * q * e +
      passiveTail a R α (8*U^2*T) S (M/4) F := by
  have hx := restricted_rate b.arc (J := activeAt M ∪ b.b.old) Finset.subset_union_left
  have hy := model_continuous b.covered b.apart b.regular b.s
  have hm := core_abs hq (by positivity : 0 ≤ 6*U) ((abs_nonneg _).trans hv.stop)
    hd.main h.duration h.period hv.stop hx hy
    (fun t ht => sum_speed (active_card M) hU hε (h.active t ht)
      (fun i hi => h.passive t ht i (Finset.subset_union_left hi)))
    (fun t ht => sum_speed (active_card M) hU hε (b.active_bound hU h ht)
      (fun i hi => by rw [model_old b.covered b.apart b.s hi]; exact h.trace t ht i hi))
    hv.compare
  rw [model_loss b.covered b.apart] at hm
  have hj := tail hR ha hF hd.recent h.duration
    (fun t ht i hi => h.passive t ht i (Finset.subset_union_right hi))
  rw [actual,reference,loss_union b.arc b.disjoint h.duration.1,add_sub_right_comm]
  exact (abs_add_le ..).trans (add_le_add hm hj)

end New
end Kirchhoff.Unified.Stage.Loss
