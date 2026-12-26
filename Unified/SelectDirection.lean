module

public import Unified.SelectScale
public import Weights.PhaseCell

@[expose] public section

/-!
# Common constants for both orientations of every retained edge

The outgoing arrays stored in the route are inverse returns. A second
application of the finite-family argument to the target data gives
the same radius, upper bound and geometric ratio for both directions.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.Factors Cascade.MarkTemplates Cascade.PassiveRoute
open Weights.Coupled Weights.Phase Set
open Forecast (Parameter)

variable {r : HalfStay.Route} {K p : ℕ} [NeZero p] {F G : Models} {q₀ : Parameter}
    {a f g d C q D R : ℝ} {z : Values p} {w : Label → ℝ}

def targetDatum (r : HalfStay.Route) (a f g : ℝ) (z : Values p)
    (M : ℕ) (i : Label) : Datum :=
  (edgeData a f g z M,localFreq a f g z M i,r.data i (2*M+1))

theorem finite_targets (hr : Prepared r K) (ha : 0 < a) (f g : ℝ) (z : Values p) :
    {t | ∃ i M, M ∈ bands K i ∧ targetDatum r a f g z M i = t}.Finite := by
  apply ((finite_edgeData ha f g z).prod
    ((finite_localFreq ha f g z K).prod hr.finite)).subset
  rintro t ⟨i,M,hm,rfl⟩
  exact ⟨⟨M,rfl⟩,⟨i,M,((mem_bands_iff ..).mp hm).1,rfl⟩,
    ⟨i,2*M+1,by rw [show (2*M+1)/2=M by omega]; exact hm,rfl⟩⟩

/-- Forward arc estimates on a target half. The central flight is
owned by the source half and is charged exactly once. -/
def OnTarget (G : Models) (q₀ : Parameter) (t : Datum) (d C q : ℝ) : Prop :=
  ∀ (h : CutAssembly.Rates t.1.1) (ρ ζ : ℝ), ζ ≤ d → ‖h-active t.1‖ ≤ ζ → |ρ-t.2.1| ≤ ζ →
    CellBounds (G t.1 h ρ) t.2.2 q₀ d C q ζ

theorem OnTarget.weaken {t : Datum} {d' C' q' : ℝ}
    (h : OnTarget G q₀ t d C q) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hr : d' ≤ d) (hc : C ≤ C') (ht : q ≤ q') :
    OnTarget G q₀ t d' C' q' := by
  intro v ρ ζ hζ hv hρ
  have H := h v ρ ζ (hζ.trans hr) hv hρ
  have hz := (abs_nonneg _).trans hρ
  refine ⟨?_,?_,?_,?_⟩
  · exact fun u hu k => (H.arc u (hu.trans hr) k).trans
      (mul_le_mul_of_nonneg_right hc (by positivity))
  · exact fun ho u hu => (H.flight ho u (hu.trans hr)).trans
      (mul_le_mul_of_nonneg_right hc (by positivity))
  · exact fun u hu w hw => (H.lip u (hu.trans hr) w (hw.trans hr)).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  · exact fun u hu k => (H.tail u (hu.trans hr) k).trans
      (mul_le_mul hc (pow_le_pow_left₀ hq ht k) (by positivity) (hC.trans hc))

def Both (r : HalfStay.Route) (K : ℕ) (F G : Models) (q₀ : Parameter)
    (a f g : ℝ) (z : Values p) (d C q : ℝ) : Prop :=
  ∀ i M, M ∈ bands K i →
    OnTemplate F q₀ (datum r a f g z M i) d C q ∧
    OnTarget G q₀ (targetDatum r a f g z M i) d C q

/-- Start with the common source constants and include one target
template at a time, only shrinking the admissible ball. -/
theorem combine_both (hr : Prepared r K) (ha : 0 < a)
    (ho : ∃ d C q : ℝ, 0 < d ∧ 0 < C ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ i M, M ∈ bands K i → OnTemplate F q₀ (datum r a f g z M i) d C q)
    (hi : ∀ i M, M ∈ bands K i → ∃ d C q : ℝ, 0 < d ∧ 0 < C ∧ 0 ≤ q ∧ q < 1 ∧
      OnTarget G q₀ (targetDatum r a f g z M i) d C q) :
    ∃ d C q : ℝ, 0 < d ∧ 0 < C ∧ 0 ≤ q ∧ q < 1 ∧ Both r K F G q₀ a f g z d C q := by
  have aux (s : Set Datum) (hs : s.Finite)
      (hx : ∀ t ∈ s, ∃ d C q : ℝ, 0 < d ∧ 0 < C ∧ 0 ≤ q ∧ q < 1 ∧
        OnTarget G q₀ t d C q) :
      ∃ d C q : ℝ, 0 < d ∧ 0 < C ∧ 0 ≤ q ∧ q < 1 ∧
        (∀ i M, M ∈ bands K i → OnTemplate F q₀ (datum r a f g z M i) d C q) ∧
        ∀ t ∈ s, OnTarget G q₀ t d C q := by
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      obtain ⟨d,C,q,hd,hc,hq,hu,h⟩ := ho
      exact ⟨d,C,q,hd,hc,hq,hu,h,by simp⟩
    | @insert t s _ _ ih =>
      obtain ⟨d,C,q,hd,hc,hq,hu,hout,hin⟩ := ih (fun u h => hx u (mem_insert_of_mem _ h))
      obtain ⟨d',C',q',hd',hc',hq',hu',hnew⟩ := hx t (mem_insert ..)
      refine ⟨min d d',max C C',max q q',lt_min hd hd',hc.trans_le (le_max_left ..),
        hq.trans (le_max_left ..),max_lt hu hu',?_,?_⟩
      · exact fun i M h => (hout i M h).weaken hc.le hq
          (min_le_left ..) (le_max_left ..) (le_max_left ..)
      intro u h
      rcases mem_insert_iff.mp h with rfl | h
      · exact hnew.weaken hc'.le hq' (min_le_right ..) (le_max_right ..) (le_max_right ..)
      exact (hin u h).weaken hc.le hq (min_le_left ..) (le_max_left ..) (le_max_left ..)
  obtain ⟨d,C,q,hd,hc,hq,hu,hout,hin⟩ :=
    aux _ (finite_targets hr ha f g z) (by
      rintro t ⟨i,M,h,rfl⟩
      exact hi i M h)
  exact ⟨d,C,q,hd,hc,hq,hu,fun i M h => ⟨hout i M h,hin _ ⟨i,M,h,rfl⟩⟩⟩

theorem Both.physical (h : Both r K F G q₀ a f g z d C q) (hR : 0 < R)
    (ha : 1 ≤ a) (hD : 0 ≤ D) (hd : D/R ≤ d)
    (hw : ∀ i, |w i - R * Ω a f g z i| ≤ D) (M : ℕ) (i : Label) (hi : M ∈ bands K i) :
    Controlled (physical F a f g z w R M i) (r.data i (2*M)) q₀ d C q (D/R) ∧
    CellBounds (physical G a f g z w R M i) (r.data i (2*M+1)) q₀ d C q (D/R) := by
  have ha' := zero_lt_one.trans_le ha
  have hsmall : D / (R * a^(M/4)) ≤ D/R :=
    div_le_div_of_nonneg_left hD hR (le_mul_of_one_le_right hR.le (one_le_pow₀ ha))
  have h₁ := (active_error hR ha' hw M).trans hsmall
  have h₂ := (local_error hR ha' hw M i).trans hsmall
  exact ⟨(h i M hi).1 _ _ _ hd h₁ h₂,(h i M hi).2 _ _ _ hd h₁ h₂⟩

end Kirchhoff.Unified.Select
