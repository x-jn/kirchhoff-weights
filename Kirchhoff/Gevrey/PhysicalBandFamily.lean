module

public import Kirchhoff.Gevrey.PhysicalBandLocal
public import Kirchhoff.Gevrey.PhysicalBandProduct
public import Kirchhoff.Gevrey.MovingProduct
public import Kirchhoff.Gevrey.FixedArcsMatches
public import Kirchhoff.Gevrey.ScaleWindow

@[expose] public section

/-!
# Uniformity over all occurrences of a passive half-stay

We index by the orbit, the retained physical mode and the half-index.
Restricting this filter to each fixed nominal half type allows the moving
product theorem to be used before any fixed point or schedule is selected.
-/

noncomputable section

namespace Kirchhoff.Gevrey.PhysicalBand

open Cascade Cascade.Trial Cascade.Directions Filter
open scoped Classical Topology

variable {B : Box} {K : ℕ} {p : Pattern B K}

structure Index (p : Pattern B K) where
  o : Orbit p
  i : Mode o.N
  r : ℕ
  edge : r/2 < 4*o.N
  used : r/2 ∈ bands K i.val

namespace Index

variable (x : Index p)

abbrev data := p.route.data x.i.val x.r
abbrev obs := observed x.o x.i x.r

theorem mem : x.data ∈ p.route.recorded K := ⟨x.i.val,x.r,x.used,rfl⟩

def large (p : Pattern B K) : Filter (Index p) := comap Index.o (Orbit.large p)

def atData (p : Pattern B K) (d : HalfStay.Data) : Filter (Index p) :=
  large p ⊓ 𝓟 {x | x.data = d}

theorem large_iff {P : Index p → Prop} :
    (∀ᶠ x in large p, P x) ↔ ∀ᶠ o in Orbit.large p, ∀ x : Index p, x.o = o → P x :=
  eventually_comap

theorem atData_iff {d : HalfStay.Data} {P : Index p → Prop} :
    (∀ᶠ x in atData p d, P x) ↔ ∀ᶠ x in large p, x.data = d → P x :=
  eventually_inf_principal

theorem eq_data (p : Pattern B K) (d : HalfStay.Data) :
    ∀ᶠ x in atData p d, x.data = d :=
  atData_iff.mpr (Eventually.of_forall fun _ h => h)

theorem tendsto_o (p : Pattern B K) (d : HalfStay.Data) :
    Tendsto Index.o (atData p d) (Orbit.large p) :=
  tendsto_comap.mono_left inf_le_left

theorem assemble {P : Index p → Prop}
    (h : ∀ d ∈ p.route.recorded K, ∀ᶠ x in atData p d, P x) :
    ∀ᶠ x in large p, P x := by
  have hf : ∀ᶠ x in large p, ∀ d ∈ p.route.recorded K, x.data = d → P x :=
    (eventually_all_finite p.prepared.finite).mpr (fun d hd => atData_iff.mp (h d hd))
  filter_upwards [hf] with x hx
  exact hx x.data x.mem rfl

theorem family (h : Regular p) {d : HalfStay.Data} (hd : d ∈ p.route.recorded K) :
    MovingProduct.Family (atData p d) d obs := by
  have ht := tendsto_o p d
  refine ⟨p.prepared.returns.mem hd, ?_, ?_, ?_, ?_, ?_⟩
  · apply tendsto_atTop.2
    intro n
    filter_upwards [ht.eventually ((Orbit.tendsto_J p).eventually (eventually_ge_atTop n))]
      with y hy
    exact hy.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (Scale.window_ge B.ha B.hshift B.hratio y.o.hw (halfMark y.r)))
  · exact Eventually.of_forall fun y j _ =>
      A_det (T := fun k => y.o.transfer k y.i)
        (fun k => ArcTable.fixedTransfer_det B.β B.E y.o.ω y.o.σ
          (fun _ => y.o.time) y.o.x k y.i) _ _ j
  · intro ε hε
    filter_upwards [ht.eventually (h.cells.near hε), eq_data p d] with y hy he
    rw [← he]
    exact hy y.i y.r y.edge y.used
  · intro ho
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [ht.eventually (h.cells.flight (half_pos hε)), eq_data p d] with y hy he
    rw [dist_eq_norm, ← he]
    have hyo : y.data.out := by rw [he]; exact ho
    exact (hy y.i y.r y.edge y.used hyo).trans_lt (half_lt_self hε)
  · apply Metric.tendsto_nhds.2
    intro ε hε
    apply eventually_curry_iff.mpr
    filter_upwards [h.tv (ε/2) (half_pos hε)] with D hD
    filter_upwards [ht.eventually hD] with y hy
    have hn : 0 ≤ MovingProduct.variation y.obs.A D (y.obs.count-D) :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [dist_zero_right, Real.norm_of_nonneg hn]
    exact (hy y.i y.r y.edge y.used).trans_lt (half_lt_self hε)

end Index

theorem Regular.approx (h : Regular p) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ o in Orbit.large p, Approx p.route K o.w o.transfer τ := by
  have hall : ∀ᶠ x in Index.large p,
      ‖x.obs.signed x.data - MovingProduct.model x.data (x.obs.phase x.data)‖ ≤ τ := by
    apply Index.assemble
    intro d hd
    filter_upwards [Index.eq_data p d,
      (Index.family h hd).limit.norm.eventually (ge_mem_nhds (by simpa using hτ : ‖(0 : Op)‖ < τ))]
      with x hx hu
    rw [hx]
    exact hu
  filter_upwards [Index.large_iff.mp hall] with o ho i r hr hi
  exact ho ⟨o,i,r,hr,hi⟩ rfl

theorem Regular.bounded (h : Regular p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ o in Orbit.large p, Bounded p.route K o.w o.transfer C := by
  have hu : ∀ᶠ C : ℝ in atTop, ∀ d ∈ p.route.recorded K,
      ∀ᶠ y in Index.atData p d, (y.obs.arcs y.data).Bounded C := by
    apply (eventually_all_finite p.prepared.finite).mpr
    intro d hd
    obtain ⟨c,_,hc⟩ := (Index.family h hd).bounded
    filter_upwards [eventually_ge_atTop c] with C hC
    filter_upwards [Index.eq_data p d, hc] with y hy hb
    rw [hy]
    exact hb.mono hC
  obtain ⟨C,hC,hb⟩ := ((eventually_ge_atTop (1:ℝ)).and hu).exists
  refine ⟨C,hC,?_⟩
  filter_upwards [Index.large_iff.mp (Index.assemble hb)] with o ho i r hr hi
  exact ho ⟨o,i,r,hr,hi⟩ rfl

end Kirchhoff.Gevrey.PhysicalBand
