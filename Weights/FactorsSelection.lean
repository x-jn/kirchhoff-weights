module

public import Weights.FactorsFree
public import Kirchhoff.Cascade.MarkedSelection

@[expose] public section

/-!
# Simultaneous selection of the periodic frequency factors

There are two different exceptional sets. At either end the marked
period test depends only on the two frequencies at that mark. In the
connection test all three frequencies may occur. The latter exclusion
for the two obstructed switches is supplied by the nominal chain.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.Factors Cascade.PassiveRoute Cascade.MarkTemplates
open Set MeasureTheory MeasureTheory.Measure Function

variable {p K m : ℕ} [NeZero p] {i : Label} {b b' : Values p}
  {a f g lo hi β : ℝ} {σ : Type*} {F : Family σ}

/-- The Boolean is indexed by the direction of the passive test.
Outgoing tests use the source mark. -/
def MarkLocal (F : Family σ) (p : ℕ) [NeZero p] (a f g : ℝ) : Prop :=
  ∀ (s : σ) (m : ℕ) (out : Bool) (b b' : Values p),
    (∀ j ∈ supportAt (if out then m else m+1), b (slot p j) = b' (slot p j)) →
    (F s (edgeData a f g b m)).mark out = (F s (edgeData a f g b' m)).mark out ∧
    (F s (edgeData a f g b m)).period out = (F s (edgeData a f g b' m)).period out

theorem markPair_congr {k : ℕ}
    (h : ∀ j ∈ supportAt k, b (slot p j) = b' (slot p j)) :
    markPair a f g b m k = markPair a f g b' m k := by
  have he (j : Label) (hj : j ∈ supportAt k) :
      localFreq a f g b m j = localFreq a f g b' m j := by
    rw [localFreq, localFreq, Ω, Ω, h j hj]
  exact Prod.ext (he ((k+3)/4,.F) (by simp [supportAt]))
    (he ((k+1)/4,.G) (by simp [supportAt]))

theorem family_local {y : Key → Pair} {T : Key → ℝ} {v : σ → Bool → Fin 2 → ℝ}
    {w : σ → EdgeData → Modal.State (Fin 3)} {L R : σ → EdgeData → ℕ → ℝ} :
    MarkLocal (family a β y T v w L R) p a f g := by
  intro s m out b b' h
  have he := markPair_congr (m := m) (a := a) (f := f) (g := g) h
  cases out <;> simp only [Bool.false_eq_true, ite_false, ite_true] at he <;>
    simp [Piece.mark, Piece.period, family, markedCoeffs, branchDurations,
    profiles, branchStates, signedState, duration, key, endpoint, edgeData, he]

/-- Only the new G spectator at an F switch and the old F spectator
at a G switch need extra input beyond the line argument. -/
def SwitchChecks (F : Family σ) (p : ℕ) [NeZero p] (a f g lo hi : ℝ) : Prop :=
  ∀ (s : σ) (b : Values p), b ∈ box lo hi → ∀ j : ℕ,
    localFreq a f g b (4*j) (j+1,.G) ∉
      BoundStates.exceptional (F s (edgeData a f g b (4*j))).c ∧
    localFreq a f g b (4*j+2) (j,.F) ∉
      BoundStates.exceptional (F s (edgeData a f g b (4*j+2))).c

def resonances (e : Piece) (out : Bool) : Set ℝ :=
  {ρ | ∃ q : ℚ, Hill.trace (e.mark out) (e.period out) ρ = 2 * Real.cos (Real.pi * (q : ℝ))}

theorem ae_no_resonance (hp : 2 * K + 6 < p) (ha : 0 < a) (hf : 0 < f) (hfg : f < g)
    (h : Continuation F p a f g lo hi) (hlocal : MarkLocal F p a f g)
    (s : σ) (out : Bool) (hm : m ∈ bands K i) :
    ∀ᵐ z : Param p ∂volume, factors z ∈ box lo hi →
      localFreq a f g (factors z) m i ∉
        resonances (F s (edgeData a f g (factors z) m)) out := by
  let bad (b : Values p) := resonances (F s (edgeData a f g b m)) out
  have hfree := free_mark hp hm (n := if out then m else m+1) (by cases out <;> simp)
  apply ae_avoid ha hf hfg hfree (inv_pos.mpr (pow_pos ha (m/4))) (bad := bad)
  · intro b hb
    have hr := h.regular s m b hb
    exact Hill.resonant_countable (hr.mark_continuous out).continuousOn
      (hr.period_pos out) (hr.mark_pos out)
  · intro b _ b' _ he
    obtain ⟨hP, hT⟩ := hlocal s m out b b' he
    simp only [bad, resonances, hP, hT]
  · have ht := Hill.measurable_trace (h.mark s m out).measurable (h.period s m out).measurable
      ((continuous_localFreq a f g m i).comp continuous_subtypeVal).measurable
    change MeasurableSet {b : box (p := p) lo hi | ∃ q : ℚ,
      Hill.trace ((F s (edgeData a f g b.val m)).mark out)
        ((F s (edgeData a f g b.val m)).period out) (localFreq a f g b.val m i) =
        2 * Real.cos (Real.pi * (q : ℝ))}
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun _ => measurableSet_eq_fun ht measurable_const

theorem ae_no_bound_state (hp : 2 * K + 6 < p) (ha : 0 < a) (hf : 0 < f) (hfg : f < g)
    (h : Continuation F p a f g lo hi) (hs : SwitchChecks F p a f g lo hi)
    (s : σ) (hm : m ∈ bands K i) :
    ∀ᵐ z : Param p ∂volume, factors z ∈ box lo hi →
      localFreq a f g (factors z) m i ∉
        BoundStates.exceptional (F s (edgeData a f g (factors z) m)).c := by
  rcases free_edge_or_switch hp hm with hfree|⟨j, rfl, rfl⟩|⟨j, rfl, rfl⟩
  · let bad (b : Values p) := BoundStates.exceptional (F s (edgeData a f g b m)).c
    apply ae_avoid ha hf hfg hfree (inv_pos.mpr (pow_pos ha (m/4))) (bad := bad)
    · intro b hb
      have hr := h.regular s m b hb
      exact BoundStates.exceptional_countable hr.connection hr.positive hr.bounded
    · intro b _ b' _ he
      simp only [bad, edgeData_congr (a := a) (f := f) (g := g) he]
    · exact BoundStates.measurableSet_exceptional (h.connection s m)
        (fun b => (h.regular s m b.val b.property).bounded)
        ((continuous_localFreq a f g m i).comp continuous_subtypeVal)
  · exact Filter.Eventually.of_forall fun z hz => (hs s _ hz j).1
  · exact Filter.Eventually.of_forall fun z hz => (hs s _ hz j).2

theorem ae_avoids [Finite σ] (hp : 2 * K + 6 < p) (ha : 0 < a)
    (hf : 0 < f) (hfg : f < g) (h : Continuation F p a f g lo hi)
    (hlocal : MarkLocal F p a f g) (hs : SwitchChecks F p a f g lo hi) :
    ∀ᵐ z : Param p ∂volume, factors z ∈ box lo hi → Avoids F a f g (factors z) K := by
  let I := (σ × Bool) × {t : Label × ℕ // t.2 ∈ bands K t.1}
  let ok (t : I) (z : Param p) :=
    let e := F t.1.1 (edgeData a f g (factors z) t.2.val.2)
    localFreq a f g (factors z) t.2.val.2 t.2.val.1 ∉
      forbidden (e.mark t.1.2) (e.period t.1.2) e.c
  have hall : ∀ᵐ z : Param p ∂volume, ∀ t : I, factors z ∈ box lo hi → ok t z := by
    refine ae_all_iff.mpr fun t => ?_
    filter_upwards [ae_no_resonance hp ha hf hfg h hlocal t.1.1 t.1.2 t.2.property,
      ae_no_bound_state hp ha hf hfg h hs t.1.1 t.2.property] with z hr hb hz
    exact fun he => he.elim (hr hz) (hb hz)
  exact hall.mono fun _ h' hb s i m hm => h' (s, ⟨(i,m), hm⟩) hb

/-- The parameters have a common G/F factor ratio. The exceptional sets
are avoided at all retained tests simultaneously, independently of the
subsequent choices of signs, time waits and terminal cut. -/
theorem select [Finite σ] (hp : 2 * K + 6 < p) (ha : 1 < a)
    (hf : 0 < f) (hfg : f < g) (hlo : 0 < lo) (hl : lo < 1) (hh : 1 < hi)
    (h : Continuation F p a f g lo hi) (hlocal : MarkLocal F p a f g)
    (hs : SwitchChecks F p a f g lo hi) :
    ∃ z : Param p, Real.exp (z none) ∈ Ioo lo hi ∧ factors z ∈ box lo hi ∧
      Avoids F a f g (factors z) K ∧ Injective (Ω a f g (factors z)) ∧
      (∀ i : Label, f * lo * a ^ i.1 ≤ Ω a f g (factors z) i ∧
        Ω a f g (factors z) i ≤ g * hi * a ^ i.1) ∧
      (∃ η : ℝ, 0 < η ∧ ∀ i j : Label, i ≠ j →
        η * max (Ω a f g (factors z) i) (Ω a f g (factors z) j) ≤
          |Ω a f g (factors z) i - Ω a f g (factors z) j|) ∧
      ∀ tag : ℕ → σ, Joined a (sequence F a f g (factors z) tag) →
        Prepared (route a f g (factors z) (sequence F a f g (factors z) tag)) K := by
  have ha₀ := zero_lt_one.trans ha
  have ht := ae_avoids hp ha₀ hf hfg h hlocal hs
  obtain ⟨z, hz, hsafe, hinj⟩ := exists_mem_of_measure_ne_zero_of_ae
    (neighborhood_pos p hl hh).ne' (ae_restrict_of_ae (ht.and (Coupled.ae_injective ha hf hfg)))
  have hb : factors z ∈ box lo hi := hz.2
  have hv := hsafe hb
  exact ⟨z, hz.1, hb, hv, hinj, Ω_bounds ha₀ hf hfg hlo hb, uniform_gap ha hf hfg hlo hb hinj,
    fun tag hj => hv.prepare ha₀ hf hfg hlo hb tag (fun m => h.regular (tag m) m _ hb) hj⟩

end Kirchhoff.Weights.Coupled
