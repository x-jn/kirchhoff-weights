module

public import Unified.SelectPath
public import Weights.FactorsChain
public import Weights.FactorsScale

@[expose] public section

/-!
# One neighborhood for the entire family of outgoing tests

Nominal active data, spectator frequencies, and reference half-stays
come from finite sets. Their actual displacements can vary freely.
One fixed realization of the continued orbit for each active template
is used for every label and every proposed count.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.Factors Cascade.MarkTemplates Cascade.PassiveRoute
open Weights.Coupled Forecast Set Filter
open scoped Classical

variable {D : HalfStay.Data} {c : Cell} {q₀ : Parameter} {R C q R' C' q' ζ : ℝ}

/-- Shrink the parameter ball, increase the Lipschitz constant, or
allow a slower geometric tail with no change to the matrices. -/
theorem Controlled.weaken (h : Controlled c D q₀ R C q ζ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hζ : 0 ≤ ζ) (hr : R' ≤ R) (hc : C ≤ C') (ht : q ≤ q') :
    Controlled c D q₀ R' C' q' ζ := by
  have hmul (u : Parameter) : C * (‖u-q₀‖ + ζ) ≤ C' * (‖u-q₀‖ + ζ) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨ha,hb⟩ := h.period u (hu.trans hr)
    exact ⟨ha,hb.trans (hmul u)⟩
  · intro u hu k
    obtain ⟨ha,hb⟩ := h.arc u (hu.trans hr) k
    exact ⟨ha,hb.trans (hmul u)⟩
  · exact fun u hu => (h.flight u (hu.trans hr)).trans (hmul u)
  · exact fun u hu v hv => (h.lip u (hu.trans hr) v (hv.trans hr)).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  · exact fun u hu k => (h.tail u (hu.trans hr) k).trans
      (mul_le_mul hc (pow_le_pow_left₀ hq ht k) (by positivity) (hC.trans hc))

/-- The first index fixes the nominal orbit, the second and third
arguments are the actual active and spectator frequencies. -/
abbrev Models := (e : EdgeData) → CutAssembly.Rates e.1 → ℝ → Cell

abbrev Datum := EdgeData × ℝ × HalfStay.Data

def OnTemplate (F : Models) (p : Parameter) (t : Datum) (R C q : ℝ) : Prop :=
  ∀ (h : CutAssembly.Rates t.1.1) (ρ ζ : ℝ), ζ ≤ R → ‖h-active t.1‖ ≤ ζ → |ρ-t.2.1| ≤ ζ →
    Controlled (F t.1 h ρ) t.2.2 p R C q ζ

variable {F : Models} {s : Set Datum} {t : Datum}

theorem OnTemplate.weaken (h : OnTemplate F q₀ t R C q) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hr : R' ≤ R) (hc : C ≤ C') (ht : q ≤ q') :
    OnTemplate F q₀ t R' C' q' := by
  intro v ρ ζ hζ hv hρ
  exact (h v ρ ζ (hζ.trans hr) hv hρ).weaken hC hq ((abs_nonneg _).trans hρ) hr hc ht

theorem combine (hs : s.Finite)
    (h : ∀ t ∈ s, ∃ R C q : ℝ, 0 < R ∧ 0 < C ∧ 0 ≤ q ∧ q < 1 ∧
      OnTemplate F q₀ t R C q) :
    ∃ R C q : ℝ, 0 < R ∧ 0 < C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ t ∈ s, OnTemplate F q₀ t R C q := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1,1,0,one_pos,one_pos,le_rfl,zero_lt_one,by simp⟩
  | @insert t s ht hs ih =>
    obtain ⟨R,C,q,hr,hc,hq,hu,h₁⟩ := h t (mem_insert ..)
    obtain ⟨R',C',q',hr',hc',hq',hu',h₂⟩ := ih (fun a ha => h a (mem_insert_of_mem _ ha))
    refine ⟨min R R', max C C', max q q',lt_min hr hr',hc.trans_le (le_max_left ..),
      hq.trans (le_max_left ..),max_lt hu hu',?_⟩
    intro a ha
    rcases mem_insert_iff.mp ha with rfl | ha
    · exact h₁.weaken hc.le hq (min_le_left ..) (le_max_left ..) (le_max_left ..)
    · exact (h₂ _ ha).weaken hc'.le hq' (min_le_right ..) (le_max_right ..) (le_max_right ..)

variable {p K : ℕ} [NeZero p] {r : HalfStay.Route} {a f g : ℝ} {b : Values p}

def datum (r : HalfStay.Route) (a f g : ℝ) (b : Values p) (m : ℕ) (i : Label) : Datum :=
  (edgeData a f g b m,localFreq a f g b m i,r.data i (2*m))

theorem finite_data (hr : Prepared r K) (ha : 0 < a) (f g : ℝ) (b : Values p) :
    {t | ∃ i m, m ∈ bands K i ∧ datum r a f g b m i = t}.Finite := by
  apply ((finite_edgeData ha f g b).prod ((finite_localFreq ha f g b K).prod hr.finite)).subset
  rintro t ⟨i,m,hm,rfl⟩
  exact ⟨⟨m,rfl⟩,⟨i,m,((mem_bands_iff ..).mp hm).1,rfl⟩,
    ⟨i,2*m,by rw [show 2*m/2=m by omega]; exact hm,rfl⟩⟩

theorem uniform_band (hr : Prepared r K) (ha : 0 < a)
    (h : ∀ i m, m ∈ bands K i → ∃ R C q : ℝ, 0 < R ∧ 0 < C ∧ 0 ≤ q ∧ q < 1 ∧
      OnTemplate F q₀ (datum r a f g b m i) R C q) :
    ∃ R C q : ℝ, 0 < R ∧ 0 < C ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ i m, m ∈ bands K i → OnTemplate F q₀ (datum r a f g b m i) R C q := by
  obtain ⟨R,C,q,hR,hC,hq,hu,h'⟩ :=
    combine (F := F) (q₀ := q₀) (finite_data hr ha f g b) (by
      rintro t ⟨i,m,hm,rfl⟩
      exact h i m hm)
  exact ⟨R,C,q,hR,hC,hq,hu,fun i m hm => h' _ ⟨i,m,hm,rfl⟩⟩

end Kirchhoff.Unified.Select
