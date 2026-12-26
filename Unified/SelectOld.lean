module

public import Unified.SelectModel

@[expose] public section

/-!
# Checking an old prefix without referring to its construction

A physical edge is compared with its continued returns at a single
parameter trace shared by all retained labels. The comparison cost is
summed on this edge only. Both half-stays and the flight use this one
sum. In particular the hypothesis is meaningful for any given prefix.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors
open Weights.CutReference Weights.Coupled Weights.Phase Modal.Mark Finset
open Forecast (Parameter)

variable {a f g β E R θ μ δ ν α D Z : ℝ}
    {V : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B₀ V y T} {X : Four m P} {p K M n s L : ℕ} [NeZero p]
    {z : Values p} {b : Levels} {r : HalfStay.Route}
    {𝒱 S H : ℕ → ℝ} {e : ℕ → ℕ} {w : Label → ℝ} {i : Label}
    {U : Label → ℕ → Op} {u : ℕ → Parameter}

def returnCost (X : Four m P) (w : Label → ℝ) (R : ℝ) (M s n : ℕ)
    (u : ℕ → Parameter) (U : Label → ℕ → Op) (i : Label) (j : ℕ) :=
  ‖U i (s+j) - fill X w R M s (fun _ => u) n i (s+j)‖

structure OldTransfers (X : Four m P) (w : Label → ℝ) (R : ℝ) (S H : ℕ → ℝ)
    (e : ℕ → ℕ) (K M : ℕ) (U : Label → ℕ → Op) (δ ν : ℝ) : Prop where
  det : ∀ i j, (U i j).det = 1
  edges : ∀ h < M,
    let s := middle S H e h
    let n := Weights.Phase.outgoing S H e h
    let L := n + 1 + minimum S H (h+1)
    ∃ u : ℕ → Parameter, (∀ j ≤ L, ‖u j - (β,E)‖ ≤ ν/2) ∧
      Forecast.variation u L ≤ ν ∧
      ∀ i, h ∈ bands K i → ∑ j ∈ range L, returnCost X w R h s n u U i j ≤ δ/4

theorem variation_le {j : ℕ} (u : ℕ → Parameter) (hj : j ≤ L) :
    Forecast.variation u j ≤ Forecast.variation u L := by
  unfold Forecast.variation
  exact sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun _ _ _ => norm_nonneg _)

theorem AtScale.edge_observations
    (h : AtScale r K (models X) (targetModels X) (β,E) a f g z b θ μ δ ν α D Z R 𝒱 S H)
    (hw : ∀ i, |w i - R * Ω a f g z i| ≤ D)
    (hD : D/R ≤ ν/2) (hi : M ∈ bands K i) (hd : ∀ j, (U i j).det = 1)
    (hu : ∀ j ≤ n+1+L, ‖u j - (β,E)‖ ≤ ν/2)
    (hv : Forecast.variation u (n+1+L) ≤ ν)
    (he : ∑ j ∈ range (n+1+L), returnCost X w R M s n u U i j ≤ δ/4) :
    (∃ P E, Regular (r.data i (2*M)) (sample (r.data i (2*M)) (U i) s n)
      P E b.C b.q (δ/2)) ∧
    ∃ P E, Regular (r.data i (2*M+1)) (sample (r.data i (2*M+1)) (U i) (s+n+1) L)
      P E b.C b.q (δ/2) := by
  obtain ⟨ho,ht⟩ := h.setup.both.physical h.ready.clock.rpos h.ready.clock.growth.le
    h.displacement (h.large.trans h.within) hw M i hi
  have heven : (r.data i (2*M)).out := by change (2*M)%2 = 0; omega
  have hodd : ¬(r.data i (2*M+1)).out := by change ¬ (2*M+1)%2 = 0; omega
  let c := returnCost X w R M s n u U i
  have hn (j) : 0 ≤ c j := norm_nonneg _
  have hc := h.setup.upper.le
  have hν : ν/2 ≤ b.radius := (half_le_self h.predict.le).trans h.within
  have hb : δ/4 + b.C*(ν/2+D/R) ≤ δ/2 := by
    linarith only [h.cost,mul_le_mul_of_nonneg_left hD hc]
  have hδ : δ/4 ≤ δ/2 := by linarith only [h.tolerance]
  have hvar : b.C * ν ≤ δ/2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h.predict.le) hc).trans h.cost
  constructor
  · refine ⟨_,_,(CellBounds.outgoing ho heven).regular (u := u) (E := c) hc hν hd
      (fun _ hj => hu _ (by omega))
      ((mul_le_mul_of_nonneg_left ((variation_le _ (by omega)).trans hv) hc).trans hvar)
      hb hδ hn ?_ ?_ ?_⟩
    · exact (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : n ≤ n+1+L))
        (fun _ _ _ => hn _)).trans he
    · intro k hk
      unfold c returnCost
      rw [timeAt,ite_eq_left heven,← transfers_after (b := z) (U := U),transfers,path,
        ite_eq_right (by omega),ite_eq_left (by omega),
        show s+n-(s+(n-(k+1))+1) = k by omega,Nat.add_sub_cancel_left]
    intro _
    have hn' : c n ≤ δ/4 :=
      (single_le_sum (f := c) (fun j _ => hn j) (mem_range.mpr (by omega : n < n+1+L))).trans he
    unfold c returnCost at hn'
    rw [← transfers_after (b := z) (U := U),transfers,path,ite_eq_right (by omega),
      ite_eq_right (lt_irrefl _),ite_eq_left rfl] at hn'
    exact hn'
  refine ⟨_,_,ht.regular (u := fun j => u (n+1+j)) (E := fun j => c (n+1+j))
    hc hν hd (fun _ hj => hu _ (by omega))
    ((mul_le_mul_of_nonneg_left ((variation_offset u (n+1) (L-1)).trans
      ((variation_le _ (by omega)).trans hv)) hc).trans hvar)
    hb hδ (fun _ => hn _) ?_ ?_ (fun h₁ => (hodd h₁).elim)⟩
  · rw [sum_range_add] at he
    exact (le_add_of_nonneg_left (sum_nonneg (s := range (n+1)) (fun j _ => hn j))).trans he
  intro k _
  unfold c returnCost
  rw [timeAt,ite_eq_right hodd,show s+(n+1+k) = s+n+1+k by omega,fill_target (z := z)]

theorem AtScale.from_returns
    (h : AtScale r K (models X) (targetModels X) (β,E) a f g z b θ μ δ ν α D Z R 𝒱 S H)
    (hw : ∀ i, |w i - R * Ω a f g z i| ≤ D)
    (hD : D/R ≤ ν/2) (hold : OldTransfers X w R S H e K M U δ ν) :
    RegularPath r S H e K M U b.C b.q (δ/2) := by
  refine ⟨hold.det,?_⟩
  intro i j hj
  obtain ⟨hm,hlt⟩ := mem_retained.mp hj
  obtain ⟨u,hu,hv,he⟩ := hold.edges _ hlt
  obtain ⟨ho,ht⟩ := h.edge_observations hw hD hm (hold.det i) hu hv (he i hm)
  have hpart : j = 2*(j/2) ∨ j = 2*(j/2)+1 := by omega
  rcases hpart with ho'|ht'
  · rw [ho',observed,halfCut_even,blockLength_even]
    exact ho
  rw [ht',observed,halfCut_odd,blockLength_odd,inCut_next,outCut,
    add_assoc (middle S H e (j/2)) (minimum S H (j/2))]
  exact ht

end Kirchhoff.Unified.Select
