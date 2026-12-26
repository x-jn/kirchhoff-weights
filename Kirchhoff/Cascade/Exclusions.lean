module

public import Kirchhoff.Cascade.Factors
public import Kirchhoff.Cascade.Resonance
public import Kirchhoff.Cascade.BoundStates

@[expose] public section

/-!
# Spectator exclusions for a periodic choice of frequency factors

An edge is described in its generation's time units by its position in the
four-edge pattern and its two pairs of active frequencies. The two tests
use different coefficients. One is periodic at a shared orbit and the
other belongs to the whole connecting trajectory.
-/

noncomputable section

namespace Kirchhoff.Cascade.Factors

open MeasureTheory Set Function Letter

/-- Information available to a continued active subsystem, in its own time unit.
Pairs are ordered by letter. On a planar edge the two pairs coincide. -/
abbrev EdgeData := Fin 4 × (ℝ × ℝ) × (ℝ × ℝ)

variable {p K : ℕ} [NeZero p] {a f g lo hi : ℝ}

/-- Frequency in the local time unit of edge `m`. -/
def localFreq (a f g : ℝ) (b : Values p) (m : ℕ) (i : Label) : ℝ :=
  (a ^ (m / 4))⁻¹ * Ω a f g b i

/-- The frequencies at mark `k`, normalized for use on edge `m`. -/
def markPair (a f g : ℝ) (b : Values p) (m k : ℕ) : ℝ × ℝ :=
  (localFreq a f g b m ((k+3)/4, F), localFreq a f g b m ((k+1)/4, G))

def edgeData (a f g : ℝ) (b : Values p) (m : ℕ) : EdgeData :=
  (Fin.ofNat 4 m, markPair a f g b m m, markPair a f g b m (m+1))

theorem continuous_localFreq (a f g : ℝ) (m : ℕ) (i : Label) :
    Continuous (fun b : Values p => localFreq a f g b m i) :=
  continuous_const.mul (continuous_Ω a f g i)

theorem continuous_markPair (a f g : ℝ) (m k : ℕ) :
    Continuous (fun b : Values p => markPair a f g b m k) :=
  (continuous_localFreq a f g m _).prodMk (continuous_localFreq a f g m _)

theorem continuous_edgeData (a f g : ℝ) (m : ℕ) :
    Continuous (fun b : Values p => edgeData a f g b m) :=
  continuous_const.prodMk ((continuous_markPair a f g m m).prodMk
    (continuous_markPair a f g m (m+1)))

theorem edgeData_congr {m : ℕ} {b b' : Values p}
    (h : ∀ j ∈ activeAt m, b (slot p j) = b' (slot p j)) :
    edgeData a f g b m = edgeData a f g b' m := by
  have e (k : ℕ) (hk : k = m ∨ k = m + 1) :
      markPair a f g b m k = markPair a f g b' m k := by
    have he (i : Label) (hi : i ∈ supportAt k) : localFreq a f g b m i = localFreq a f g b' m i := by
      have hm : i ∈ activeAt m := by
        rw [activeAt, Finset.mem_union]
        rcases hk with rfl | rfl
        · exact .inl hi
        · exact .inr hi
      rw [localFreq, localFreq, Ω, Ω, h i hm]
    exact Prod.ext (he ((k+3)/4,F) (by simp [supportAt]))
      (he ((k+1)/4,G) (by simp [supportAt]))
  exact Prod.ext rfl (Prod.ext (e m (.inl rfl)) (e (m+1) (.inr rfl)))

/-- The finite list of all normalized frequencies within a fixed band includes
both signs of the relative generation displacement. -/
theorem finite_localFreq (ha : 0 < a) (f g : ℝ) (b : Values p) (K : ℕ) :
    {r : ℝ | ∃ i m, WithinBand K i m ∧ localFreq a f g b m i = r}.Finite := by
  let S := (Fin p × Letter) × Fin (K+1) × Fin (K+1)
  let E (s : S) := ((a ^ s.2.2.val)⁻¹ * a ^ s.2.1.val) * base f g s.1.2 * b s.1
  apply (Set.finite_range E).subset
  rintro _ ⟨i, m, h, rfl⟩
  rw [WithinBand] at h
  refine ⟨(slot p i, ⟨i.1 - m/4, by omega⟩, ⟨m/4 - i.1, by omega⟩), ?_⟩
  have he : (a ^ (m / 4 - i.1))⁻¹ * a ^ (i.1 - m/4) =
      (a ^ (m/4))⁻¹ * a ^ i.1 := by
    rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff (pow_pos ha _).ne' (pow_pos ha _).ne',
      ← pow_add, ← pow_add, show i.1 - m / 4 + m / 4 = i.1 + (m / 4 - i.1) by omega]
  exact show ((a ^ (m / 4 - i.1))⁻¹ * a ^ (i.1 - m/4)) * base f g i.2 * b (slot p i) =
    (a ^ (m/4))⁻¹ * (a ^ i.1 * base f g i.2 * b (slot p i)) by rw [he, mul_assoc, mul_assoc,
      mul_assoc (a ^ i.1)]

theorem finite_edgeData (ha : 0 < a) (f g : ℝ) (b : Values p) :
    (Set.range (edgeData a f g b)).Finite := by
  have h := finite_localFreq ha f g b 1
  apply (Set.finite_univ.prod ((h.prod h).prod (h.prod h))).subset
  rintro _ ⟨m, rfl⟩
  have hh (k : ℕ) (hk : k = m ∨ k = m+1) :
      markPair a f g b m k ∈
        {r : ℝ | ∃ i n, WithinBand 1 i n ∧ localFreq a f g b n i = r} ×ˢ
        {r : ℝ | ∃ i n, WithinBand 1 i n ∧ localFreq a f g b n i = r} := by
    exact ⟨⟨((k+3)/4,F), m, by simp only [WithinBand]; omega, rfl⟩,
      ⟨((k+1)/4,G), m, by simp only [WithinBand]; omega, rfl⟩⟩
  exact ⟨Set.mem_univ _, hh m (.inl rfl), hh (m+1) (.inr rfl)⟩

/-- Any data computed from a signed template and a passive in-band frequency
take only finitely many values, uniformly over all generation cutoffs. -/
theorem finite_templates {σ X : Type*} [Finite σ] (ha : 0 < a) (f g : ℝ)
    (b : Values p) (K : ℕ) (F : σ → EdgeData → ℝ → X) :
    {x : X | ∃ s i m, m ∈ bands K i ∧
      F s (edgeData a f g b m) (localFreq a f g b m i) = x}.Finite := by
  have h := (Set.finite_univ (α := σ)).prod
    ((finite_edgeData ha f g b).prod (finite_localFreq ha f g b K))
  apply (h.image (fun z => F z.1 z.2.1 z.2.2)).subset
  rintro _ ⟨s, i, m, hm, rfl⟩
  exact ⟨(s, edgeData a f g b m, localFreq a f g b m i),
    ⟨Set.mem_univ _, ⟨m, rfl⟩, ⟨i, m, ((mem_bands_iff ..).mp hm).1, rfl⟩⟩, rfl⟩

/-- Forbidden frequencies on one edge. `P` is the coefficient on a marked
periodic orbit of duration `T`. `C` belongs to the connecting orbit. -/
def forbidden (P : ℝ → ℝ) (T : ℝ) (C : ℝ → ℝ) : Set ℝ :=
  {ρ : ℝ | ∃ q : ℚ, Hill.trace P T ρ = 2 * Real.cos (Real.pi * (q : ℝ))} ∪
    BoundStates.exceptional C

theorem forbidden_countable {P C : ℝ → ℝ} {T : ℝ}
    (hP : ContinuousOn P (Icc 0 T)) (hT : 0 < T) (hPpos : ∀ t ∈ Icc 0 T, 0 < P t)
    (hC : Continuous C) (hCpos : ∀ t, 0 < C t) (hB : ∃ M, ∀ t, |C t| ≤ M) :
    (forbidden P T C).Countable :=
  (Hill.resonant_countable hP hT hPpos).union
    (BoundStates.exceptional_countable hC hCpos hB)

/-- Measurability of exclusion uses both analytic trace data and compactness of
families of decaying solutions. Countability alone would not justify Fubini. -/
theorem measurableSet_forbidden {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] {P C : A → ℝ → ℝ} {T ρ : A → ℝ}
    (hP : Measurable (uncurry P)) (hT : Measurable T)
    (hC : Continuous (uncurry C)) (hB : ∀ x, ∃ M, ∀ t, |C x t| ≤ M)
    (hρ : Continuous ρ) : MeasurableSet {x | ρ x ∈ forbidden (P x) (T x) (C x)} := by
  have ht := Hill.measurable_trace hP hT hρ.measurable
  have hS : MeasurableSet {x | ∃ q : ℚ,
      Hill.trace (P x) (T x) (ρ x) = 2 * Real.cos (Real.pi * (q : ℝ))} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun _ => measurableSet_eq_fun ht measurable_const
  exact hS.union (BoundStates.measurableSet_exceptional hC hB hρ)

theorem no_exponential {P C : ℝ → ℝ} {T ρ : ℝ}
    (h : ρ ∉ forbidden P T C) (hρ : 0 < ρ) {x v : ℝ → ℝ}
    (hs : BoundStates.Solves C ρ x v) {M μ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ)
    (hx : ∀ t, |x t| ≤ M * Real.exp (-μ * |t|))
    (hv : ∀ t, |v t| ≤ M * Real.exp (-μ * |t|)) :
    ∀ t, x t = 0 ∧ v t = 0 := by
  intro t
  have hn : ¬ (x t ≠ 0 ∨ v t ≠ 0) := fun hn =>
    h (.inr (BoundStates.mem_exceptional_of_exponential hρ hs hM hμ hx hv ⟨t, hn⟩))
  simpa using hn

/-- Both concrete exclusions hold for every spectator and every signed choice
of endpoint. The sign type can include an endpoint tag. No branch is selected
by inspecting the spectator. -/
def Excludes {σ : Type*} (a f g : ℝ) (K : ℕ) (b : Values p)
    (P : σ → EdgeData → ℝ → ℝ) (T : σ → EdgeData → ℝ) (C : σ → EdgeData → ℝ → ℝ) : Prop :=
  ∀ s i m, m ∈ bands K i →
    localFreq a f g b m i ∉ forbidden (P s (edgeData a f g b m)) (T s (edgeData a f g b m))
      (C s (edgeData a f g b m))

theorem Excludes.trace_ne {σ : Type*} {b : Values p}
    {P C : σ → EdgeData → ℝ → ℝ} {T : σ → EdgeData → ℝ}
    (h : Excludes a f g K b P T C) (s : σ) {i : Label} {m : ℕ} (hm : m ∈ bands K i)
    (q : ℚ) :
    Hill.trace (P s (edgeData a f g b m)) (T s (edgeData a f g b m))
      (localFreq a f g b m i) ≠ 2 * Real.cos (Real.pi * (q : ℝ)) :=
  fun he => h s i m hm (.inl ⟨q, he⟩)

theorem Excludes.no_bound_state {σ : Type*} {b : Values p}
    {P C : σ → EdgeData → ℝ → ℝ} {T : σ → EdgeData → ℝ}
    (h : Excludes a f g K b P T C) (s : σ) {i : Label} {m : ℕ} (hm : m ∈ bands K i) :
    localFreq a f g b m i ∉ BoundStates.exceptional (C s (edgeData a f g b m)) :=
  fun he => h s i m hm (.inr he)

/-- Choose the factors after the active systems have been fixed on a box.
Continuity is needed only along the actual parametrized families, without
extending these continuations to all real frequency pairs. -/
theorem choose_band_factors {σ : Type*} [Finite σ] (hp : 2 * K + 6 < p)
    (ha : 1 < a) (hf : 0 < f) (hfg : f < g) (hlo : 0 < lo) (hhi : lo < hi)
    (P : σ → EdgeData → ℝ → ℝ) (T : σ → EdgeData → ℝ) (C : σ → EdgeData → ℝ → ℝ)
    (hP : ∀ s m, Continuous (uncurry (fun b : box (p := p) lo hi => P s (edgeData a f g b.val m))))
    (hT : ∀ s m, Continuous (fun b : box (p := p) lo hi => T s (edgeData a f g b.val m)))
    (hC : ∀ s m, Continuous (uncurry (fun b : box (p := p) lo hi => C s (edgeData a f g b.val m))))
    (hTpos : ∀ s m, ∀ b : Values p, b ∈ box lo hi → 0 < T s (edgeData a f g b m))
    (hPpos : ∀ s m, ∀ b : Values p, b ∈ box lo hi →
      ∀ t ∈ Icc 0 (T s (edgeData a f g b m)), 0 < P s (edgeData a f g b m) t)
    (hCpos : ∀ s m, ∀ b : Values p, b ∈ box lo hi → ∀ t, 0 < C s (edgeData a f g b m) t)
    (hB : ∀ s m, ∀ b : Values p, b ∈ box lo hi → ∃ M, ∀ t, |C s (edgeData a f g b m) t| ≤ M) :
    ∃ b : Values p, b ∈ box lo hi ∧ Excludes a f g K b P T C ∧
      Injective (Ω a f g b) ∧
      (∀ i : Label, f * lo * a ^ i.1 ≤ Ω a f g b i ∧ Ω a f g b i ≤ g * hi * a ^ i.1) ∧
      ∃ η : ℝ, 0 < η ∧ ∀ i j : Label, i ≠ j →
        η * max (Ω a f g b i) (Ω a f g b j) ≤ |Ω a f g b i - Ω a f g b j| := by
  let I := σ × {z : Label × ℕ // z.2 ∈ bands K z.1}
  let edge (t : I) := t.2.val.2
  let label (t : I) := t.2.val.1
  let scale (t : I) := (a ^ (edge t / 4))⁻¹
  let E (t : I) (b : Values p) := edgeData a f g b (edge t)
  let bad (t : I) (b : Values p) := forbidden (P t.1 (E t b)) (T t.1 (E t b)) (C t.1 (E t b))
  have hs (t : I) : 0 < scale t := inv_pos.mpr (pow_pos (zero_lt_one.trans ha) _)
  have hc (t : I) (b : Values p) (hb : b ∈ box lo hi) : (bad t b).Countable := by
    let y : box (p := p) lo hi := ⟨b, hb⟩
    exact forbidden_countable ((hP t.1 (edge t)).uncurry_left y).continuousOn
      (hTpos _ _ b hb) (hPpos _ _ b hb) ((hC t.1 (edge t)).uncurry_left y)
      (hCpos _ _ b hb) (hB _ _ b hb)
  have he (t : I) (b : Values p) (_ : b ∈ box lo hi) (b' : Values p) (_ : b' ∈ box lo hi)
      (h : ∀ j ∈ activeAt (edge t), b (slot p j) = b' (slot p j)) : bad t b = bad t b' := by
    have e : E t b = E t b' := edgeData_congr h
    simp only [bad, e]
  have hm (t : I) : MeasurableSet {b : box (p := p) lo hi |
      scale t * Ω a f g b.val (label t) ∈ bad t b.val} := by
    exact measurableSet_forbidden ((hP t.1 (edge t)).measurable)
      ((hT t.1 (edge t)).measurable) (hC t.1 (edge t))
      (fun y => hB _ _ y.val y.property)
      ((continuous_localFreq a f g (edge t) (label t)).comp continuous_subtypeVal)
  obtain ⟨b, hb, ht, hu⟩ := choose hp ha hf hfg hlo hhi edge label scale bad
    (fun t => t.2.property) hs hc he hm
  exact ⟨b, hb, fun s i m h => ht (s, ⟨(i,m), h⟩), hu⟩

end Kirchhoff.Cascade.Factors
