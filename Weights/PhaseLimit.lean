module

public import Weights.PhaseRun

@[expose] public section

/-!
# Limit of the tested physical transfers

The coverage condition is local to a single transfer. No assumption
of convergence for unused high-frequency entries is needed. All
finite scores of the limiting array retain the same positive margin.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Filter
open scoped Topology

variable {K m s a b : ℕ} {r : HalfStay.Route} {S H D : ℕ → ℝ} {η : ℝ}
    {e : ℕ → ℕ} {T : ℕ → Label → ℕ → Op} {U : Label → ℕ → Op} {i : Label}

def Seen (S H : ℕ → ℝ) (e : ℕ → ℕ) (K : ℕ) (i : Label) (s : ℕ) : Prop :=
  ∃ m ∈ bands K i, middle S H e m ≤ s ∧ s < middle S H e (m+1)

theorem StablePath.step_limit (h : StablePath r S H e K T η D)
    (hb : Budgeted η D) (hs : Seen S H e K i s) :
    ∃ P : Op, Tendsto (fun M => T M i s) atTop (𝓝 P) := by
  obtain ⟨m,hm,h₁,h₂⟩ := hs
  have hu : Summable (fun M => dist (T M i s) (T (M+1) i s)) := by
    rw [← summable_nat_add_iff (m+1)]
    refine Summable.of_nonneg_of_le (fun _ => dist_nonneg) ?_
      ((summable_nat_add_iff (m+1)).mpr hb.2.1)
    intro M
    rw [dist_eq_norm]
    exact h.2.2.2 _ i m (mem_retained.mpr ⟨hm,by omega⟩) s h₁ h₂
  exact cauchySeq_tendsto_of_complete
    (cauchySeq_of_summable_dist (f := fun M => T M i s) hu)

theorem segment_limit {X : ℕ → ℕ → Op} {Y : ℕ → Op}
    (h : ∀ s, a ≤ s → s < a+b → Tendsto (fun M => X M s) atTop (𝓝 (Y s))) :
    Tendsto (fun M => segment (X M) a b) atTop (𝓝 (segment Y a b)) := by
  induction b with
  | zero => exact tendsto_const_nhds
  | succ b ih =>
    simp only [segment_succ]
    exact (h (a+b) (by omega) (by omega)).mul (ih (fun s h₁ h₂ => h _ h₁ (by omega)))

theorem MarkTest.converges (t : MarkTest K r.H i a b)
    (h : ∀ i s, Seen S H e K i s → Tendsto (fun M => T M i s) atTop (𝓝 (U i s))) :
    Tendsto (fun M => scores r S H e (T M) i a b) atTop (𝓝 (scores r S H e U i a b)) := by
  have ht : Tendsto (fun M => travel (T M i) (outCut S H e a) (inCut S H e b)) atTop
      (𝓝 (travel (U i) (outCut S H e a) (inCut S H e b))) := by
    apply segment_limit
    intro s hl hu
    obtain ⟨m,hm,hm₁,hm₂⟩ := t.locate (S := S) (H := H) (e := e)
      le_rfl hl (by omega : s < inCut S H e b)
    exact h i s ⟨m,(mem_retained.mp hm).1,hm₁,hm₂⟩
  have hc : Continuous (fun P : Op => incoming r i b (P (beforeFlight r i a))) :=
    (incoming r i b).continuous.comp (continuous_id.clm_apply continuous_const)
  exact hc.continuousAt.tendsto.comp ht

theorem StablePath.limit_pass (h : StablePath r S H e K T η D) (hb : Budgeted η D)
    (hx : ∀ i s, Seen S H e K i s → Tendsto (fun M => T M i s) atTop (𝓝 (U i s))) :
    ∀ M, RoutePass r S H e U K M η := by
  intro M i a b t _
  apply ge_of_tendsto (t.converges hx).abs
  filter_upwards [eventually_ge_atTop b] with m hm
  exact (hb.bounds m).1.trans (h.1 m i a b t hm)

/-- The extension by the identity outside the union of passive bands
is immaterial for every retained scalar test. -/
theorem StablePath.limits (h : StablePath r S H e K T η D) (hb : Budgeted η D)
    (hd : ∀ M i s, (T M i s).det = 1) :
    ∃ U : Label → ℕ → Op, (∀ i s, (U i s).det = 1) ∧
      (∀ i s, Seen S H e K i s → Tendsto (fun M => T M i s) atTop (𝓝 (U i s))) ∧
      (∀ i s, ¬Seen S H e K i s → U i s = 1) ∧
      (∀ M, RoutePass r S H e U K M η) ∧
      ∀ i a b, MarkTest K r.H i a b →
        Tendsto (fun M => scores r S H e (T M) i a b) atTop (𝓝 (scores r S H e U i a b)) := by
  have he (i : Label) (s : ℕ) : ∃ P : Op, P.det = 1 ∧
      (Seen S H e K i s → Tendsto (fun M => T M i s) atTop (𝓝 P)) ∧
      (¬Seen S H e K i s → P = 1) := by
    by_cases hs : Seen S H e K i s
    · obtain ⟨P,hP⟩ := h.step_limit hb hs
      refine ⟨P,?_,fun _ => hP,fun hn => (hn hs).elim⟩
      exact tendsto_nhds_unique_of_eventuallyEq
        (ContinuousLinearMap.continuous_det.continuousAt.tendsto.comp hP)
        tendsto_const_nhds (Eventually.of_forall (fun M => hd M i s))
    exact ⟨1,segment_det_one (hd 0 i) 0 0,fun hy => (hs hy).elim,fun _ => rfl⟩
  choose U hU hx hn using he
  exact ⟨U,hU,hx,hn,h.limit_pass hb hx,fun _ _ _ t => t.converges hx⟩

end Kirchhoff.Weights.Phase
