module

public import Unified.CutPeriodControl
public import Weights.FactorsOperators
public import Weights.OldCutBox
public import Weights.CutTransferSamples
public import Weights.CutCommon

@[expose] public section

/-!
# All signed spectator frequencies on all four ideal edges

Compactness is used only for the active parameters, the section
coordinates, and normalized time. The constant in the comparison
therefore applies to the whole real frequency axis.
-/

noncomputable section

namespace Kirchhoff.Unified.CutPeriod

open Filter Set Metric Modal Modal.Mark Cascade Cascade.MarkTemplates Cascade.Factors CutAssembly
open Weights Weights.Coupled Weights.CutReference
open scoped Topology

theorem compact_cut {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
    {b : Cut r k} {j : Fin 3} {S : Set (Params r)}
    (hs : IsCompact S) (hin : S ⊆ b.source j) (hp : ∀ z ∈ S, 0 < z.1.1.1) :
    ∀ᶠ C : ℝ in atTop, ∀ x ∈ S, ∀ y ∈ S, ∀ ρ σ : ℝ,
      ‖cutTransfer b j (x,ρ) - cutTransfer b j (y,σ)‖ ≤ C * (|ρ| * ‖x-y‖ + |ρ-σ|) := by
  have h := uniform_transfer hs (F := Old.cutPeriod b j)
    (fun _ hu => Old.smooth_cut (hin hu))
    (fun z hz => Old.positive_cut (hin hz) (hp z hz))
  filter_upwards [h] with C hC x hx y hy ρ σ
  rw [cutTransfer_period (hin hx),cutTransfer_period (hin hy)]
  exact hC _ hx _ hy ρ σ

variable {a f g β E δ D : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {m : MovingMarks β E B V y T}
    {P : System a f g β E y T} {X : Four m P}

def nodes (X : Four m P) (r : Fin 4) (δ : ℝ) (j : Fin 3) :=
  Old.visitsOn (Old.inputs a f g β E r δ) (X r).x j

theorem nodes_valid (H : Room X δ D) (r : Fin 4) (j : Fin 3) :
    IsCompact (nodes X r δ j) ∧ nodes X r δ j ⊆ (P r).b.source j ∧
      ∀ x ∈ nodes X r δ j, 0 < x.1.1.1 := by
  have hs := Old.compact_inputs a f g β E r δ
  have hx (p) (hp : p ∈ Old.inputs a f g β E r δ) :=
    ((X r).smooth p (Old.inputs_inside H r hp)).1.continuousAt
  have hi := Old.inside_on (b := (P r).b) hs hx
    (fun p hp => ((X r).continued p (Old.inputs_inside H r hp)).inside)
  have hn : nodes X r δ j ⊆ Prod.fst ⁻¹' Old.inputs a f g β E r δ :=
    closure_minimal (fun _ hu => hu.1) (hs.isClosed.preimage continuous_fst)
  exact ⟨Old.compact_on hs (fun p hp => (hx p hp).continuousWithinAt) j,
    hi j,fun u hu => Old.inputs_positive H r _ (hn hu)⟩

theorem compare_nodes (H : Room X δ D) (r : Fin 4) :
    ∀ᶠ C : ℝ in atTop, ∀ j, ∀ u ∈ nodes X r δ j, ∀ v ∈ nodes X r δ j, ∀ ρ σ : ℝ,
      ‖cutTransfer (P r).b j (u,ρ) - cutTransfer (P r).b j (v,σ)‖ ≤
        C * (|ρ| * ‖u-v‖ + |ρ-σ|) := by
  refine eventually_all.mpr fun j => ?_
  obtain ⟨hs,hi,hp⟩ := nodes_valid H r j
  exact compact_cut hs hi hp

theorem norm_nodes (H : Room X δ D) :
    ∀ᶠ C : ℝ in atTop, ∀ r j, ∀ u ∈ nodes X r δ j, ∀ ρ : ℝ,
      ‖cutTransfer (P r).b j (u,ρ)‖ ≤ C := by
  refine eventually_all.mpr fun r => eventually_all.mpr fun j => ?_
  obtain ⟨hs,hi,hp⟩ := nodes_valid H r j
  obtain ⟨A,_,ha⟩ := (uniform_guard hs (F := Old.cutPeriod (P r).b j)
    (fun _ hu => Old.smooth_cut (hi hu))
    (fun z hz => Old.positive_cut (hi hz) (hp z hz))).exists
  filter_upwards [eventually_ge_atTop (2 * Damping.Arcs.factor A 1)] with C hC u hu ρ
  have hg := ha u hu
  rw [cutTransfer_period (hi hu),read_unit hg.valid.2.1]
  have ht := hg.control.original hg.valid.2.1 (right_mem_Icc.mpr zero_le_one)
    (show 0 ≤ (Old.cutPeriod (P r).b j u).speed ρ * 0 by simp)
  exact (Directions.ofPairOp_bound _).trans ((mul_le_mul_of_nonneg_left ht (by norm_num)).trans hC)

theorem end_mem (H : Room X δ D) (r : Fin 4) (d : Bool)
    {p} (hp : p ∈ Old.inputs a f g β E r δ) :
    (p,Reference.mark (m := m) (P := P r) (h := CutReference.nominalRates a f g r) d p) ∈
      nodes X r δ (Reference.returnTag d) := by
  have hc := (X r).continued p (Old.inputs_inside H r hp)
  have hn := Weights.Inverse.nominal_of_continued hc (X r).rate
  have hs (j) : IsClosed (nodes X r δ j) := isClosed_closure
  cases d
  · apply (hs 0).mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hn.past)
    filter_upwards [eventually_lt_atBot (0 : ℤ)] with n hi
    exact Old.visit_mem (x := (X r).x) hp (Cut.tag_left hi)
  · apply (hs 2).mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hn.future)
    filter_upwards [eventually_gt_atTop (0 : ℤ)] with n hi
    exact Old.visit_mem (x := (X r).x) hp (Cut.tag_right hi)

structure Comparison (X : Four m P) (r : Fin 4) (δ C : ℝ) : Prop where
  steps : ∀ p ∈ Old.inputs a f g β E r δ, ∀ q ∈ Old.inputs a f g β E r δ, ∀ ρ σ : ℝ, ∀ i,
    ‖matrixStep (P r).b (X r).x i (p,ρ) - matrixStep (P r).b (X r).x i (q,σ)‖ ≤
      C * (|ρ| * ‖p-q‖ + |ρ-σ|)
  periods : ∀ p ∈ Old.inputs a f g β E r δ, ∀ q ∈ Old.inputs a f g β E r δ,
    ∀ ρ σ : ℝ, ∀ d,
    let U := Reference.periodMatrix (m := m) (P := P r) (h := CutReference.nominalRates a f g r) d
    ‖U (p,ρ) - U (q,σ)‖ ≤ C * (|ρ| * ‖p-q‖ + |ρ-σ|)
  tails : ∀ p ∈ Old.inputs a f g β E r δ, ∀ ρ σ : ℝ, ∀ d n, 0 < n →
    let U := Reference.periodMatrix (m := m) (P := P r) (h := CutReference.nominalRates a f g r) d
    ‖matrixStep (P r).b (X r).x (Reference.index d n) (p,ρ) - U (p,σ)‖ ≤
      C * (|ρ| * Real.exp (-δ*n) + |ρ-σ|)

theorem compare_edge (H : Room X δ D) (r : Fin 4) :
    ∀ᶠ C : ℝ in atTop, Comparison X r δ C := by
  obtain ⟨M,hM,hm⟩ := ((eventually_gt_atTop 0).and (compare_nodes H r)).exists
  obtain ⟨A,_,ha⟩ := (X r).decay
  let K := max (1 + 2 * (X r).C) A
  have hK : 1 ≤ K := le_trans (by linarith only [(X r).bound]) (le_max_left (1+2*(X r).C) A)
  have hk : 2 * (X r).C ≤ K := le_trans (by linarith) (le_max_left (1+2*(X r).C) A)
  filter_upwards [eventually_ge_atTop (M*K)] with C hC
  have aux {p q : MovingMarks.Base r} {u v : Chart r} {j : Fin 3} {N : ℝ}
      (hu : (p,u) ∈ nodes X r δ j) (hv : (q,v) ∈ nodes X r δ j) (ρ σ : ℝ)
      (hpq : ‖p-q‖ ≤ N) (huv : ‖u-v‖ ≤ K*N) :
      ‖cutTransfer (P r).b j ((p,u),ρ) - cutTransfer (P r).b j ((q,v),σ)‖ ≤
        C * (|ρ| * N + |ρ-σ|) := by
    have hn := (norm_nonneg _).trans hpq
    have hpn : ‖(p,u)-(q,v)‖ ≤ K*N := by
      rw [Prod.norm_def]
      exact max_le (hpq.trans (le_mul_of_one_le_left hn hK)) huv
    have he : |ρ| * ‖(p,u)-(q,v)‖ + |ρ-σ| ≤ K * (|ρ| * N + |ρ-σ|) := by
      rw [mul_add,mul_left_comm K |ρ|]
      exact add_le_add (mul_le_mul_of_nonneg_left hpn (abs_nonneg _))
        (le_mul_of_one_le_left (abs_nonneg _) hK)
    refine (hm j _ hu _ hv ρ σ).trans ((mul_le_mul_of_nonneg_left he hM.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC (by positivity)
  constructor
  · intro p hp q hq ρ σ i
    have hi := (((X r).x p - (X r).x q).norm_coe_le_norm i).trans
      ((X r).control.ordinary p (Old.inputs_inside H r hp) q (Old.inputs_inside H r hq))
    exact aux (Old.visit_mem (x := (X r).x) hp (n := i) rfl)
      (Old.visit_mem (x := (X r).x) hq (n := i) rfl) ρ σ le_rfl
      (hi.trans (mul_le_mul_of_nonneg_right
        ((show (X r).C ≤ 2*(X r).C by linarith only [(X r).bound]).trans hk) (norm_nonneg _)))
  · intro p hp q hq ρ σ d
    have ht := (X r).marks_lipschitz p (Old.inputs_inside H r hp) q (Old.inputs_inside H r hq)
    apply aux (end_mem H r d hp) (end_mem H r d hq) ρ σ le_rfl
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
    cases d
    · exact ht.1
    · exact ht.2
  · intro p hp ρ σ d n hn U
    have hi : Cut.tag (Reference.index d n) = Reference.returnTag d := by
      cases d
      · exact Cut.tag_left (by simp [Reference.index,hn])
      · exact Cut.tag_right (by simp [Reference.index,hn])
    have he : ‖(X r).x p (Reference.index d n) -
        Reference.mark (m := m) (P := P r) (h := CutReference.nominalRates a f g r) d p‖ =
        ‖(X r).deviation d n p‖ := by cases d <;> rfl
    rw [matrixStep,hi]
    apply aux (N := Real.exp (-δ*n)) (Old.visit_mem (x := (X r).x) hp hi)
      (end_mem H r d hp) ρ σ (by rw [sub_self,norm_zero]; positivity)
    rw [he]
    have hd : ‖(X r).deviation d n p‖ ≤ (X r).size d n p :=
      le_add_of_nonneg_right (norm_nonneg _)
    refine (hd.trans (ha p (Old.inputs_inside H r hp) d n)).trans ?_
    exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (H.rates r)) (Nat.cast_nonneg _))) (Real.exp_pos _).le
        (zero_le_one.trans hK)

theorem compare_all (H : Room X δ D) : ∀ᶠ C : ℝ in atTop, ∀ r, Comparison X r δ C :=
  eventually_all.mpr (compare_edge H)

end Kirchhoff.Unified.CutPeriod
