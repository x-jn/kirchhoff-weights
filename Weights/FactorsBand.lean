module

public import Weights.FactorsSelection
public import Weights.FactorsDecay
public import Weights.FactorsTypes

@[expose] public section

/-!
# The frequency lemma on a continued family

The single vector chosen in the smaller parameter space gives a
uniform gap, the physical trace exclusions at both ends of each band
edge, and absence of a nonzero solution vanishing at both infinities.
No waiting schedule is needed here.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.Factors Cascade.PassiveRoute Cascade.MarkTemplates
open Set Filter Function Topology

variable {p K : ℕ} [NeZero p] {a f g lo hi β : ℝ} {σ : Type*} {F : Family σ}
  {z : Param p}

/-- The witnesses used in the frequency lemma, all for one array. -/
structure Chosen (F : Family σ) (a f g lo hi : ℝ) (K : ℕ) (z : Param p) : Prop where
  grows : 1 < a
  lower : 0 < f
  ordered : f < g
  low : 0 < lo
  ratio : Real.exp (z none) ∈ Ioo lo hi
  box_mem : factors z ∈ box lo hi
  avoids : Avoids F a f g (factors z) K
  injective : Injective (Ω a f g (factors z))
  separation : ∃ η : ℝ, 0 < η ∧ ∀ i j : Label, i ≠ j →
    η * max (Ω a f g (factors z) i) (Ω a f g (factors z) j) ≤
      |Ω a f g (factors z) i - Ω a f g (factors z) j|
  regular : ∀ s m, (F s (edgeData a f g (factors z) m)).Regular

theorem choose [Finite σ] (hp : 2 * K + 6 < p) (ha : 1 < a)
    (hf : 0 < f) (hfg : f < g) (hlo : 0 < lo) (hl : lo < 1) (hh : 1 < hi)
    (h : Continuation F p a f g lo hi) (hlocal : MarkLocal F p a f g)
    (hs : SwitchChecks F p a f g lo hi) :
    ∃ z : Param p, Chosen F a f g lo hi K z := by
  obtain ⟨z, hv, hb, hav, hinj, _, hgap, _⟩ :=
    Coupled.select hp ha hf hfg hlo hl hh h hlocal hs
  exact ⟨z, ha, hf, hfg, hlo, hv, hb, hav, hinj, hgap, fun s m => h.regular s m _ hb⟩

theorem Chosen.bounds (H : Chosen F a f g lo hi K z) (i : Label) :
    f * lo * a ^ i.1 ≤ Ω a f g (factors z) i ∧ Ω a f g (factors z) i ≤ g * hi * a ^ i.1 :=
  Ω_bounds (zero_lt_one.trans H.grows) H.lower H.ordered H.low H.box_mem i

theorem Chosen.relative_pos (H : Chosen F a f g lo hi K z) (m : ℕ) (i : Label) :
    0 < localFreq a f g (factors z) m i := by
  have ha := zero_lt_one.trans H.grows
  exact mul_pos (inv_pos.mpr (pow_pos ha _)) (Ω_pos ha H.lower H.ordered H.low H.box_mem i)

theorem Chosen.quotient (H : Chosen F a f g lo hi K z) (l : ℕ) :
    Ω a f g (factors z) (l,.G) / Ω a f g (factors z) (l,.F) =
      Real.exp (z none) * g / f := by
  have ha := zero_lt_one.trans H.grows
  have hf := H.lower
  have hχ : 0 < χ z l := factors_pos _ _
  rw [family_F, family_G]
  field_simp

/-- (F1), (F2), and (F3), in the clock of the incident edge. For (F3)
the result also covers the cases with an elliptic endpoint. -/
theorem Chosen.tests (H : Chosen F a f g lo hi K z) :
    (∃ η : ℝ, 0 < η ∧ ∀ i j : Label, i ≠ j →
      η * Ω a f g (factors z) i ≤ |Ω a f g (factors z) i - Ω a f g (factors z) j|) ∧
    ∀ s i m, m ∈ bands K i →
      let ρ := localFreq a f g (factors z) m i
      let e := F s (edgeData a f g (factors z) m)
      (∀ out (q : ℚ), Hill.trace (e.mark out) (e.period out) ρ ≠
        2 * Real.cos (Real.pi * (q : ℝ))) ∧
      (∀ x v, BoundStates.Solves e.c ρ x v →
        Tendsto (fun t => (x t,v t)) atBot (𝓝 0) →
        Tendsto (fun t => (x t,v t)) atTop (𝓝 0) → ∀ t, x t = 0 ∧ v t = 0) := by
  obtain ⟨η, hη, hgap⟩ := H.separation
  refine ⟨⟨η, hη, fun i j hij =>
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hη.le).trans (hgap i j hij)⟩, ?_⟩
  intro s i m hm ρ e
  have he (out : Bool) : ρ ∉ forbidden (e.mark out) (e.period out) e.c :=
    H.avoids (s,out) i m hm
  exact ⟨fun out q h => he out (.inl ⟨q,h⟩), fun _ _ =>
    no_decay (H.regular s m) (H.relative_pos m i) he⟩

theorem Chosen.prepare [Finite σ] (H : Chosen F a f g lo hi K z)
    (tag : ℕ → σ) (hj : Joined a (sequence F a f g (factors z) tag)) :
    Prepared (route a f g (factors z) (sequence F a f g (factors z) tag)) K :=
  H.avoids.prepare (zero_lt_one.trans H.grows) H.lower H.ordered H.low H.box_mem
    tag (fun m => H.regular (tag m) m) hj

variable {y : Key → Pair} {T : Key → ℝ} {v : σ → Bool → Fin 2 → ℝ}
  {w : σ → EdgeData → Modal.State (Fin 3)} {L R : σ → EdgeData → ℕ → ℝ}

/-- The trace test at either end, in a single global clock. This also
takes account of the generation change at the terminal mark. -/
theorem Chosen.physical_trace [Finite σ]
    (H : Chosen (family a β y T v w L R) a f g lo hi K z)
    (hv : ∀ s d j, v s d j ^ 2 = 1) (tag : ℕ → σ)
    (ht : ∀ m, 0 < physicalDuration a f g (factors z) T m)
    (i : Label) (r : ℕ) (hr : r/2 ∈ bands K i) (q : ℚ) :
    Hill.trace (coeffAt β a f g (factors z) y (halfMark r))
      (physicalDuration a f g (factors z) T (halfMark r)) (Ω a f g (factors z) i) ≠
        2 * Real.cos (Real.pi * (q : ℝ)) := by
  have ha := zero_lt_one.trans H.grows
  have hj := joined (β := β) (y := y) (T := T) (b := factors z) (f := f) (g := g)
    w L R tag ha hv
  have h := ((H.prepare tag hj).returns i r hr).nonresonance q
  have hc : Continuous (coeffAt β a f g (factors z) y (halfMark r)) :=
    profile_continuous β _ _
  simp only [HalfStay.Route.data, route_periods w L R tag ha hv ht, physicalPeriods,
    ← euclidean_eq_periodOp hc (ht _).le, PassiveTransfer.euclidean_trace hc (ht _).le] at h
  exact h

end Kirchhoff.Weights.Coupled
