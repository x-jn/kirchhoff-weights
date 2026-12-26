module

public import Kirchhoff.Gevrey.MeanTransferOrbitJumps
public import Kirchhoff.Gevrey.StationaryOrbitData
public import Kirchhoff.Gevrey.ArcStabilityData

@[expose] public section

/-!
# From active variation to variation of the true step means

Consecutive returns use the stability theorem on their common time interval.
In a single edge, only the central flight and the last step of each nonempty
half can contribute an exceptional jump. No comparisons across two types of
sections or between different edges are needed.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MeanTransfer.Means

open Real Set Finset Filter Cascade Trial
open Kirchhoff.Gevrey.MeanTransfer.Path (count cut)
open Stationary (atNode mark activeCost activeCost_nonneg)
open scoped Topology

variable {B : Box} {K N j : ℕ} {p : Pattern B K} {o : Orbit p}
  {w : ℕ → ℕ} {M V L C δ : ℝ} {F : ℕ → ℝ}

/-- A cut in the global list of transfer stamps. -/
def start (w : ℕ → ℕ) (m : ℕ) (out : Bool) :=
  if out then offset w m else offset w m + w m + 1

theorem stamp_at {e : Fin (4*N)} {out : Bool} {i : ℕ} (hi : i ≤ w (mark e out)) :
    stamp (atNode w e out i) = start w e.val out + i := by
  rw [stamp,Stationary.index_at hi,Stationary.edge_at]
  cases out <;> simp only [start, Bool.false_eq_true,ite_true,ite_false]; omega

theorem half_end (hM : 0 ≤ M) (hb : ∀ k, F k ≤ M) (s n : ℕ) :
    (∑ i ∈ range n, F (s+i)) ≤ (∑ i ∈ range (n-1), F (s+i)) + M := by
  cases n with
  | zero => simp [hM]
  | succ n =>
    rw [Nat.succ_sub_one, sum_range_succ]
    exact add_le_add le_rfl (hb _)

def Halves (N : ℕ) (w : ℕ → ℕ) (F : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ (e : Fin (4*N)) (out : Bool),
    (∑ i ∈ range (w (mark e out)-1), F (start w e.val out + i)) ≤ C

theorem Halves.edge (h : Halves N w F C) (hM : 0 ≤ M) (hb : ∀ k, F k ≤ M)
    (e : Fin (4*N)) :
    (∑ i ∈ range (Trial.length w e.val), F (offset w e.val + i)) ≤ 2*C + 3*M := by
  have h₁ := (half_end hM hb (start w e.val true) (w (mark e true))).trans
    (add_le_add (h e true) le_rfl)
  have h₂ := (half_end hM hb (start w e.val false) (w (mark e false))).trans
    (add_le_add (h e false) le_rfl)
  simp only [start,mark,Bool.false_eq_true,ite_true,ite_false] at h₁ h₂
  rw [Trial.length,sum_range_add,sum_range_succ]
  simp only [← Nat.add_assoc]
  exact (add_le_add (add_le_add h₁ (hb _)) h₂).trans_eq (by ring)

theorem block_eq (w : ℕ → ℕ) (F : ℕ → ℝ) (j : ℕ) :
    (∑ k ∈ range (count w j), F (cut w j + k)) =
      ∑ r ∈ range 4, ∑ i ∈ range (Trial.length w (4*j+r)), F (offset w (4*j+r)+i) := by
  let z := fun m => ∑ k ∈ range (offset w m), F k
  have hz (m : ℕ) : (∑ i ∈ range (Trial.length w m), F (offset w m + i)) = z (m+1)-z m := by
    unfold z
    rw [offset_succ,sum_range_add,add_sub_cancel_left]
  simp_rw [hz]
  rw [show (∑ r ∈ range 4, (z (4*j+r+1) - z (4*j+r))) =
    z (4*j+4) - z (4*j) by
      simpa only [Nat.add_assoc,Nat.add_zero] using sum_range_sub (fun r => z (4*j+r)) 4]
  have he := Path.cut_add_count w j
  unfold cut at he
  rw [Nat.mul_succ] at he
  unfold z cut
  rw [← he,sum_range_add,add_sub_cancel_left]

theorem Halves.cap (h : Halves N w F C) (hM : 0 ≤ M)
    (hf : ∀ k, 0 ≤ F k) (hb : ∀ k, F k ≤ M) :
    Raw.Cap N w F (4*(2*C+3*M)) := by
  intro j hj
  have hsub : Finset.range (count w j-1) ⊆ Finset.range (count w j) :=
    range_mono (Nat.sub_le ..)
  apply (sum_le_sum_of_subset_of_nonneg (f := fun k => F (cut w j+k))
    hsub (fun _ _ _ => hf _)).trans
  rw [block_eq]
  calc
    _ ≤ ∑ _r ∈ range 4, (2*C+3*M) := by
      apply sum_le_sum
      intro r hr
      have := mem_range.mp hr
      exact h.edge hM hb ⟨4*j+r,by omega⟩
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; norm_num

def M₀ (B : Box) := B.β + ShortArcs.ceiling B.β B.E + 1

theorem M₀_nonneg (B : Box) : 0 ≤ M₀ B := by
  have hb := B.hβ.1
  have he := B.hE.1
  unfold M₀ ShortArcs.ceiling
  positivity

def observation (o : Orbit p) (s : Node o.N o.w) : Segment :=
  ⟨fun u => Modal.coeff B.β (o.arc s u),o.time s⟩

theorem observation_bounded (o : Orbit p) {s t : Node o.N o.w} (h : Step s t) :
    Segment.Bounded (M₀ B) (observation o s) := by
  have hd := (o.short.flight s t h).duration
  refine ⟨(half_pos B.hd).le.trans hd.1,?_,?_⟩
  · exact continuous_iff_continuousAt.mpr fun u =>
      (ShortArcs.hasDerivAt_coeff B.β (rates o.ω o.σ s) (o.input s) u).continuousAt
  · intro u hu
    have hc := (o.short.bounds s).control.coefficient B.hβ.1
      (t := u) ⟨hu.1,hu.2.trans hd.2⟩
    have he : 0 < (observation o s).c u := (half_pos B.hβ.1).trans_le hc.1
    rw [abs_of_pos he]
    exact hc.2.1

/-- Outside the physical list the default zero-duration arc has mean β.
Including this harmless last dummy value shortens the edge decomposition. -/
theorem mean_bound (o : Orbit p) (k : ℕ) : |o.stepMean k| ≤ M₀ B := by
  by_cases hk : k < offset o.w (4*o.N)
  · obtain ⟨s,t,h,rfl⟩ := Trial.step_at (w := o.w) (N := o.N) hk
    rw [o.stepMean_eq h]
    exact (observation_bounded o h).mean_le
  · have he : o.stepMean k = B.β := by
      simp [Orbit.stepMean,Raw.mean,Orbit.observedArcs,Fixed.arcs,outgoing,hk,
        segment,Segment.mean,Far.Arc.coeffAt,Modal.flow_zero,Modal.coeff]
    rw [he,abs_of_pos B.hβ.1]
    unfold M₀ ShortArcs.ceiling
    linarith [sq_nonneg B.β,B.hE.1]

theorem increment_bound (o : Orbit p) (k : ℕ) :
    Raw.increment o.observedArcs B.β k ≤ 2 * M₀ B := by
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (mean_bound o (k+1)) (mean_bound o k))

/-- Uniform Lipschitz control at the two ideal section times. -/
def Nominal (o : Orbit p) (L : ℝ) : Prop :=
  ∀ s t u : Node o.N o.w, Step s t → Step t u → chart s = chart t → chart t = chart u →
    |p.nominal o.x s - p.nominal o.x t| ≤ L * activeCost o s t

def halfFactor (B : Box) (C : ℝ) := Segment.factor (M₀ B) (B.d/2) * C

theorem halfFactor_nonneg (B : Box) (hC : 0 ≤ C) : 0 ≤ halfFactor B C := by
  have hm := M₀_nonneg B
  have hd := B.hd
  unfold halfFactor Segment.factor
  positivity

theorem consecutive (o : Orbit p) (hn : Nominal o L)
    (ha : ArcStability.Adjacent p L C δ o.J)
    {s t u : Node o.N o.w} (hs : Step s t) (ht : Step t u)
    (hc : chart s = chart t) (hc' : chart t = chart u) :
    Raw.increment o.observedArcs B.β (stamp s) ≤ halfFactor B C * activeCost o s t := by
  have hl := ha o rfl s t u hs ht hc hc' _ (activeCost_nonneg o s t)
    (Stationary.tol_le_activeCost o s t)
    (fun i hi => by rw [norm_sub_rev]; exact Stationary.activeCost_bound o s t i hi)
    (hn s t u hs ht hc hc')
  have hd := (o.short.flight s t hs).duration
  have hclose : Segment.Close (observation o s) (observation o t) (C * activeCost o s t) :=
    ⟨hl.duration, fun r hr => hl.coefficient _ ⟨hr.1,
      ((le_min_iff.mp hr.2).1.trans hd.2)⟩⟩
  change |o.stepMean (stamp s+1) - o.stepMean (stamp s)| ≤ _
  rw [← hs.stamp_eq,abs_sub_comm,o.stepMean_eq hs,o.stepMean_eq ht,halfFactor,mul_assoc]
  exact hclose.mean_le (observation_bounded o hs) (observation_bounded o ht) (half_pos B.hd)
    (hd.1.trans (le_max_left ..))


def Internal (o : Orbit p) (V : ℝ) : Prop :=
  ∀ (e : Fin (4*o.N)) (out : Bool),
    (∑ i ∈ range (o.w (mark e out)),
      activeCost o (atNode o.w e out i) (atNode o.w e out (i+1))) ≤ V

theorem half (o : Orbit p) (hn : Nominal o L)
    (ha : ArcStability.Adjacent p L C δ o.J) (hC : 0 ≤ C)
    (hv : Internal o V) :
    Halves o.N o.w (Raw.increment o.observedArcs B.β) (halfFactor B C * V) := by
  intro e out
  let n := o.w (mark e out)
  let Z := fun i => activeCost o (atNode o.w e out i) (atNode o.w e out (i+1))
  have hs : (∑ i ∈ range (n-1), Z i) ≤ V := by
    apply le_trans _ (hv e out)
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le ..))
      (fun _ _ _ => activeCost_nonneg ..)
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (halfFactor_nonneg B hC))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have hi₀ : i+1 < o.w (mark e out) := by have := mem_range.mp hi; omega
  have hi₁ := Nat.lt_of_succ_lt hi₀
  rw [← stamp_at hi₁.le]
  exact consecutive o hn ha (Stationary.step_at hi₁) (Stationary.step_at hi₀)
    (by simp) (by simp)

def variationCost (B : Box) (C V : ℝ) := 4 * (2 * (halfFactor B C * V) + 3 * (2 * M₀ B))

theorem variationCost_nonneg (B : Box) (hC : 0 ≤ C) (hV : 0 ≤ V) :
    0 ≤ variationCost B C V := by
  have hf := halfFactor_nonneg B hC
  have hm := M₀_nonneg B
  unfold variationCost
  positivity

theorem variation (o : Orbit p) (hn : Nominal o L)
    (ha : ArcStability.Adjacent p L C δ o.J) (hC : 0 ≤ C)
    (hv : Internal o V) : o.MeanVariation (variationCost B C V) :=
  (half o hn ha hC hv).cap (mul_nonneg (by norm_num) (M₀_nonneg B))
    (fun _ => abs_nonneg _) (increment_bound o)

theorem eventually_variation (htv : Stationary.BoundedTV p)
    (hn : ∀ᶠ o in Orbit.large p, Nominal o L)
    (ha : ∀ᶠ J : ℕ in atTop, ArcStability.Adjacent p L C δ J) (hC : 0 ≤ C) :
    ∃ V ≥ (0:ℝ), ∀ᶠ o in Orbit.large p, o.MeanVariation V := by
  obtain ⟨D,hD,hv⟩ := htv
  refine ⟨variationCost B C D, variationCost_nonneg B hC hD, ?_⟩
  filter_upwards [hn,(Orbit.tendsto_J p).eventually ha,hv] with o h₀ h₁ h₂
  exact variation o h₀ h₁ hC h₂

theorem eventually_far (B : Box) :
    ∀ᶠ K : ℕ in atTop, ∀ p : Pattern B K, Stationary.BoundedTV p →
      ∀ L C δ : ℝ, (∀ᶠ o in Orbit.large p, Nominal o L) →
      (∀ᶠ J : ℕ in atTop, ArcStability.Adjacent p L C δ J) → 0 ≤ C →
      ∀ᶠ o in Orbit.large p, o.FarBounds := by
  filter_upwards [Orbit.eventually_far_of_means B] with K hK
  intro p htv L C δ hn ha hC
  obtain ⟨V,hV,hv⟩ := eventually_variation htv hn ha hC
  filter_upwards [hK p V hV,hv] with o h h'
  exact h h'

end Kirchhoff.Gevrey.MeanTransfer.Means

#print axioms Kirchhoff.Gevrey.MeanTransfer.Means.Halves.cap
#print axioms Kirchhoff.Gevrey.MeanTransfer.Means.consecutive
#print axioms Kirchhoff.Gevrey.MeanTransfer.Means.eventually_variation
#print axioms Kirchhoff.Gevrey.MeanTransfer.Means.eventually_far
