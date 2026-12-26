module

public import Kirchhoff.Certificate.TableRatios
public import Kirchhoff.Cascade.Bands
public import Kirchhoff.Dynamics.Itinerary
public import Kirchhoff.Dynamics.Lift
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Two changes of frequency and the two planar links

The two window comparisons have opposite orientations. For either replacement
the next source is therefore the high-ratio word of the current replacement.
The planar link can be cut at the start of that word and continued with the
same word forever. The index of a copy and the index of an elementary section
hit are treated separately throughout.

The frequency identities at the end of a generation use nominal frequencies.
The embeddings and the shared physical period at a join work for arbitrary
frequencies respecting the labels.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain

open Filter Topology Set
open Itinerary Cascade Cascade.Letter Certificate.Table Modal

/-- The lower-ratio source words, indexed by the frequency being replaced. -/
def low : Letter → Word
  | F => .a
  | G => .b

def high : Letter → Word
  | F => .b
  | G => .a

def other : Letter → Letter
  | F => G
  | G => F

@[simp] theorem low_other (j : Letter) : low (other j) = high j := by cases j <;> rfl
@[simp] theorem high_other (j : Letter) : high (other j) = low j := by cases j <;> rfl

def totalArc (c : Node → ℝ) (P : Word) : ℝ := (P.nodes.map c).sum

def ratio (c d : Node → ℝ) (P : Word) : ℝ :=
  Real.sqrt (totalArc d P / (-totalArc c P))

def quarterTime (c d : Node → ℝ) (P : Word) : ℝ :=
  Real.pi / (2 * Real.sqrt (-totalArc c P * totalArc d P))

/-- Independent of the particular marks used to compute the integrals. -/
theorem orders_of_windows {Cfa Dfa Cga Dga Cfb Dfb Cgb Dgb : ℝ}
    (hAf : Window 11711 Cfa Dfa) (hAg : Window 2115 Cga Dga)
    (hBf : Window 11733 Cfb Dfb) (hBg : Window 2090 Cgb Dgb) :
    (0 < Real.sqrt (Dfa / (-Cfa)) ∧ Real.sqrt (Dfa / (-Cfa)) < Real.sqrt (Dfb / (-Cfb))) ∧
    (0 < Real.sqrt (Dgb / (-Cgb)) ∧ Real.sqrt (Dgb / (-Cgb)) < Real.sqrt (Dga / (-Cga))) :=
  ⟨⟨lt_trans (by norm_num) hAf.lower,
    lt_trans hAf.upper (lt_trans (by norm_num) hBf.lower)⟩,
   ⟨lt_trans (by norm_num) hBg.lower,
    lt_trans hBg.upper (lt_trans (by norm_num) hAg.lower)⟩⟩

/-- The signs and strict ordering follow from the rational tests for the
individual arcs, with all ninety contributions retained in the long word. -/
theorem strict_orders {c d : Letter → Node → ℝ}
    (h : ∀ i, (output i).Cf.Mem (c F i) ∧ (output i).Df.Mem (d F i) ∧
      (output i).Cg.Mem (c G i) ∧ (output i).Dg.Mem (d G i)) (j : Letter) :
    (0 < ratio (c j) (d j) (low j) ∧ ratio (c j) (d j) (low j) < ratio (c j) (d j) (high j)) ∧
    ∀ P : Word, totalArc (c j) P < 0 ∧ 0 < totalArc (d j) P ∧
      totalArc (d j) P = -totalArc (c j) P * ratio (c j) (d j) P ^ 2 ∧
      0 < quarterTime (c j) (d j) P := by
  have hAf := word_A_f (fun i _ => (h i).1) (fun i _ => (h i).2.1)
  have hBf := word_B_f (fun i _ => (h i).1) (fun i _ => (h i).2.1)
  have hAg := word_A_g (fun i _ => (h i).2.2.1) (fun i _ => (h i).2.2.2)
  have hBg := word_B_g (fun i _ => (h i).2.2.1) (fun i _ => (h i).2.2.2)
  constructor
  · obtain ⟨hf,hg⟩ := orders_of_windows hAf hAg hBf hBg
    cases j
    · exact hf
    · exact hg
  · intro P
    obtain ⟨k,hk⟩ : ∃ k, Window k (totalArc (c j) P) (totalArc (d j) P) := by
      cases j <;> cases P
      · exact ⟨_, hAf⟩
      · exact ⟨_, hBf⟩
      · exact ⟨_, hAg⟩
      · exact ⟨_, hBg⟩
    have ha := neg_pos.mpr hk.C_neg
    refine ⟨hk.C_neg, hk.D_pos, ?_, ?_⟩
    · rw [ratio, hk.square, mul_div_cancel₀ _ ha.ne']
    · exact div_pos Real.pi_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos ha hk.D_pos)))

/-- One more turn multiplies the crossing value by the signed quotient.
The same sufficiently large finite count works for both replacements. -/
theorem common_turns {L H δ : Letter → ℝ} (hL : ∀ j, 0 < L j)
    (hLH : ∀ j, L j < H j) (hδ : ∀ j, 0 < δ j) :
    ∀ᶠ m : ℕ in atTop, ∀ j : Letter,
      0 < |L j * (-(L j / H j)) ^ m| ∧ |L j * (-(L j / H j)) ^ m| < δ j := by
  have one (j : Letter) : ∀ᶠ m : ℕ in atTop,
      0 < |L j * (-(L j / H j)) ^ m| ∧ |L j * (-(L j / H j)) ^ m| < δ j := by
    have hH := (hL j).trans (hLH j)
    have hq := div_pos (hL j) hH
    have hq' := (div_lt_one hH).mpr (hLH j)
    have ht : Tendsto (fun m : ℕ => L j * (L j / H j) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul (L j)
    filter_upwards [ht.eventually (gt_mem_nhds (hδ j))] with m hm
    rw [abs_mul, abs_of_pos (hL j), abs_pow, abs_neg, abs_of_pos hq]
    exact ⟨mul_pos (hL j) (pow_pos hq _), hm⟩
  filter_upwards [one F, one G] with m hF hG j
  cases j
  · exact hF
  · exact hG

def dilation (ε : ℝ) : ℝ := 1 + ε ^ 2

def copies (t ε : ℝ) : ℕ := ⌊t / ε⌋₊

theorem copies_bounds {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    (copies t ε : ℝ) * ε ≤ t ∧ t < ((copies t ε : ℝ) + 1) * ε :=
  ⟨(le_div_iff₀ he).mp (Nat.floor_le (div_pos ht he).le),
   (div_lt_iff₀ he).mp (Nat.lt_floor_add_one (t / ε))⟩

/-- Arbitrary fixed finite schedules may contain the middle turns as well
as the quarters of the periodic ends. Every entry is counted in words. -/
theorem long_stays {I : Type*} [Finite I] {t : I → ℝ} (ht : ∀ i, 0 < t i) (k : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i : I, k < copies (t i) ε ∧
      (copies (t i) ε : ℝ) * ε ≤ t i ∧ t i < ((copies (t i) ε : ℝ) + 1) * ε := by
  apply eventually_all.mpr
  intro i
  have hp : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  filter_upwards [Ioo_mem_nhdsGT (div_pos (ht i) hp)] with ε hε
  refine ⟨Nat.le_floor ((le_div_iff₀ hε.1).mpr ?_), copies_bounds (ht i) hε.1⟩
  rw [mul_comm]
  exact ((lt_div_iff₀ hp).mp hε.2).le

theorem small_dilation :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ 1 < dilation ε ∧ dilation ε < 18 / 5 := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
  unfold dilation
  exact ⟨hε.1, lt_add_of_pos_right _ (pow_pos hε.1 _), by nlinarith [hε.1, hε.2]⟩

/-- Choose a single detuning after fixing the turns. Both open right-hand
conditions and every rounding constraint hold at this same value. -/
theorem common_detuning {I : Type*} [Finite I] {t : I → ℝ} (ht : ∀ i, 0 < t i) (k : ℕ)
    {U V : Set ℝ} (hU : U ∈ 𝓝[>] (0 : ℝ)) (hV : V ∈ 𝓝[>] (0 : ℝ)) :
    ∃ ε ∈ U ∩ V, (0 < ε ∧ 1 < dilation ε ∧ dilation ε < 18 / 5) ∧
      ∀ i : I, k < copies (t i) ε ∧
        (copies (t i) ε : ℝ) * ε ≤ t i ∧ t i < ((copies (t i) ε : ℝ) + 1) * ε := by
  apply Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ))
  filter_upwards [hU, hV, small_dilation, long_stays ht k] with ε h₁ h₂ h₃ h₄
  exact ⟨⟨h₁,h₂⟩,h₃,h₄⟩

/-- The right period begins with the high-ratio word. Its word lengths
`r` and `s` count copies, independent of the number of section hits. -/
def alternating (j : Letter) (r s : ℕ) (k : ℤ) : Word :=
  if k % ((r : ℤ) + s) < r then high j else low j

theorem alternating_period (j : Letter) (r s : ℕ) :
    Function.Periodic (alternating j r s) ((r : ℤ) + s) := by
  intro k
  simp [alternating, Int.add_emod_right]

theorem alternating_H {j : Letter} {r s : ℕ} {k : ℤ} (hk : 0 ≤ k) (hk' : k < r) :
    alternating j r s k = high j := by
  rw [alternating, Int.emod_eq_of_lt hk (by omega), ite_eq_left hk']

theorem alternating_L {j : Letter} {r s : ℕ} {k : ℤ} (hk : (r : ℤ) ≤ k)
    (hk' : k < (r : ℤ) + s) : alternating j r s k = low j := by
  rw [alternating, Int.emod_eq_of_lt (by omega) hk', ite_eq_right (not_lt_of_ge hk)]

theorem start_run {σ : ℤ → Word} {P : Word} {k : ℤ} {n : ℕ}
    (h : ∀ i : ℤ, k ≤ i → i < k + n → σ i = P) :
    start σ (k + n) = start σ k + (n : ℤ) * P.hits := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, start_succ, h _ (by omega) (by omega),
      ih (fun i hi hi' => h i hi (by omega))]
    ring

def cycleHits (j : Letter) (r s : ℕ) : ℤ :=
  (r : ℤ) * (high j).hits + (s : ℤ) * (low j).hits

theorem cycleHits_F (r s : ℕ) : cycleHits F r s = r * 90 + (s : ℤ) := by
  simp [cycleHits, high, low]

theorem cycleHits_G (r s : ℕ) : cycleHits G r s = (r : ℤ) + s * 90 := by
  simp [cycleHits, high, low]

theorem start_alternating (j : Letter) (r s : ℕ) :
    start (alternating j r s) ((r : ℤ) + s) = cycleHits j r s := by
  have hH := start_run (σ := alternating j r s) (P := high j) (k := 0) (n := r)
    (fun i hi hi' => alternating_H hi (by omega))
  rw [zero_add, start_zero, zero_add] at hH
  rw [start_run (P := low j) (fun i hi hi' => alternating_L hi hi'), hH]
  rfl

/-- The same slow duration may require very different numbers of hits. -/
theorem period_alternating (j : Letter) (r s : ℕ) :
    Function.Periodic (labels (alternating j r s)) (cycleHits j r s) := by
  rw [← start_alternating]
  exact periodic_labels (alternating_period j r s)

def left (j : Letter) : ℤ → Node := labels (fun _ => low j)

def right (j : Letter) (r s : ℕ) : ℤ → Node := labels (alternating j r s)

def planar (j : Letter) (r s : ℕ) : ℤ → Node :=
  splice (right j r s) (left (other j))

theorem path_left (j : Letter) : Path (left j) := path_labels _

theorem path_right (j : Letter) (r s : ℕ) : Path (right j r s) := path_labels _

theorem path_planar (j : Letter) (r s : ℕ) : Path (planar j r s) := path_splice _ _

theorem period_left (j : Letter) : Function.Periodic (left j) (low j).hits := by
  have h := periodic_labels (show Function.Periodic (fun _ : ℤ => low j) 1 from fun _ => rfl)
  rw [show (1 : ℤ) = 0 + 1 by rfl, start_succ, start_zero, zero_add] at h
  exact h

theorem planar_negative {n : ℤ} (hn : n < 0) (j : Letter) (r s : ℕ) :
    planar j r s n = right j r s n := ite_eq_left hn

theorem planar_nonneg {n : ℤ} (hn : 0 ≤ n) (j : Letter) (r s : ℕ) :
    planar j r s n = left (other j) n := ite_eq_right (not_lt_of_ge hn)

/-- The chosen splice extends the first high-ratio stay. In particular
the incoming and outgoing codes need not jump at the origin. -/
theorem planar_through_high (j : Letter) (r s : ℕ) {n : ℤ}
    (hn : n < (r : ℤ) * (high j).hits) : planar j r s n = right j r s n := by
  by_cases hneg : n < 0
  · exact planar_negative hneg j r s
  rw [planar_nonneg (by omega), left, low_other, right]
  symm
  let σ := alternating j r s
  obtain ⟨k, ⟨hk,hk'⟩, _⟩ := existsUnique_word σ n
  have h0 : 0 ≤ k := by
    by_contra! hkn
    have hw := (start_strictMono σ).monotone (show k+1 ≤ 0 by omega)
    rw [start_zero] at hw
    omega
  have hH : ∀ i : ℤ, 0 ≤ i → i < 0 + ↑r → σ i = high j :=
    fun i hi hi' => alternating_H hi (by omega)
  have hsr := start_run hH
  rw [zero_add, start_zero, zero_add] at hsr
  have hkr : k < r := (start_strictMono σ).lt_iff_lt.mp (hk.trans_lt (hsr ▸ hn))
  refine labels_same_offset (m := k) hk hk' (hH _ h0 (by omega)) ?_
  have hs := start_translate σ (fun _ => high j) 0 0 k
    (fun i hi hi' => hH _ (by omega) (by omega))
  rw [zero_add, start_zero, start_zero, sub_zero, sub_zero] at hs
  rw [hs]

theorem marker_iff (σ : ℤ → Word) (n : ℤ) :
    labels σ n = 46 ↔ ∃ k : ℤ, σ k = .b ∧ n = start σ k + 45 := by
  constructor
  · intro hn
    obtain ⟨k,⟨hk,hk'⟩,_⟩ := existsUnique_word σ n
    have hl := labels_val hk hk'
    rw [hn] at hl
    change 46 = _ at hl
    refine ⟨k, ?_⟩
    cases h : σ k <;> simp [h] at hl ⊢
    omega
  · rintro ⟨k,hw,rfl⟩
    apply Fin.ext
    rw [labels_val (k := k) (by omega) (by rw [start_succ, hw]; simp)]
    rw [hw]
    simp

/-- Node 46 distinguishes the two ends of either planar link, even with
an arbitrary shift of the reference phase in elementary hits. -/
theorem distinct_markers (j : Letter) {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (a : ℤ) : ¬ ∀ n : ℤ, right j r s n = 46 ↔ left (other j) (n + a) = 46 := by
  intro h
  cases j with
  | F =>
    have h0 : right F r s 45 = 46 :=
      (marker_iff _ _).mpr ⟨0, alternating_H le_rfl (by omega), by simp⟩
    have hper : Function.Periodic (left (other F)) 90 := by
      simpa [other, low] using period_left (other F)
    have h1 := (h 45).mp h0
    rw [show 45 + a = -45 + a + 90 by omega, hper] at h1
    obtain ⟨k,hw,hk⟩ := (marker_iff _ _).mp ((h (-45)).mpr h1)
    have hk' := start_succ (alternating F r s) k
    rw [hw, Word.hits_b] at hk'
    have heq : k + 1 = 0 :=
      (start_strictMono (alternating F r s)).injective (by rw [start_zero]; omega)
    have hlast := alternating_period F r s k
    rw [alternating_L (by omega) (by omega), hw] at hlast
    cases hlast
  | G =>
    let σ := alternating G r s
    have h0 : right G r s (start σ r + 45) = 46 :=
      (marker_iff _ _).mpr ⟨r, alternating_L le_rfl (by omega), rfl⟩
    obtain ⟨_,hw,_⟩ := (marker_iff _ _).mp ((h _).mp h0)
    cases hw

section PlanarLinks

variable {R γ : ℝ} {T : Node → Node → Point → Point} {b : Node → Node → ℝ}
  {u v : ℤ → Point}

/-- Given the planar end orbits of consecutive switches at their shared
frequencies, the two-sided solution on the splice tracks those actual orbits.
Uniqueness excludes a different continuation in the same rectangles. -/
theorem planar_link (j : Letter) (r s : ℕ)
    (h : ∀ i k, Follows i k → Valid R γ (T i k) (b i k))
    (hu : IsOrbit R (OnPath T (right j r s)) u)
    (hv : IsOrbit R (OnPath T (left (other j))) v) :
    Function.Periodic u (cycleHits j r s) ∧ Function.Periodic v (high j).hits ∧
    (∀ u', IsOrbit R (OnPath T (right j r s)) u' → u' = u) ∧
    (∀ v', IsOrbit R (OnPath T (left (other j))) v' → v' = v) ∧
    ∃! z, IsOrbit R (OnPath T (planar j r s)) z ∧
      (∀ d : ℕ, dist (z (-1-d)) (u (-1-d)) ≤ 2 * R * γ ^ d) ∧
      (∀ d : ℕ, dist (z d) (v d) ≤ 2 * R * γ ^ d) := by
  have hperiod := period_left (other j)
  rw [low_other] at hperiod
  have hp := path_planar j r s
  refine ⟨hu.path_periodic h (path_right j r s) (period_alternating j r s),
    hv.path_periodic h (path_left _) hperiod,
    fun _ h' => (existsUnique_path_orbit h (path_right j r s)).unique h' hu,
    fun _ h' => (existsUnique_path_orbit h (path_left (other j))).unique h' hv, ?_⟩
  obtain ⟨z,hz,huniq⟩ := existsUnique_path_orbit h hp
  refine ⟨z, ⟨hz, ?_, ?_⟩, fun z' hz' => huniq z' hz'.1⟩
  · exact hz.left_tail hu h hp (k := -1) (fun _ hj => planar_negative (by omega) j r s)
  · simpa using hz.right_tail hv h hp (k := 0) (fun _ hj => planar_nonneg hj j r s)

end PlanarLinks

/-! ## Frequencies and shared physical sections -/

def vertex (m : ℕ) (i : Fin 2) : Label :=
  if i = 0 then ((m + 3) / 4, F) else ((m + 1) / 4, G)

def pair (f g : ℝ) (i : Fin 2) : ℝ := if i = 0 then f else g

def nominal (a : ℝ) (ℓ : Label) : ℝ :=
  a ^ ℓ.1 * (if ℓ.2 = F then 1 else 18 / 5)

/-- All supports use a single assignment of frequencies to labels. -/
def atMark (ω : Label → ℝ) (m : ℕ) : Fin 2 → ℝ := ω ∘ vertex m

theorem vertex_injective (m : ℕ) : Function.Injective (vertex m) := by
  intro i k
  fin_cases i <;> fin_cases k <;> simp [vertex]

theorem vertex_mem (m : ℕ) (i : Fin 2) : vertex m i ∈ supportAt m := by
  fin_cases i <;> simp [vertex, supportAt]

theorem atMark_eq (ω : Label → ℝ) (m : ℕ) :
    atMark ω m = pair (ω ((m + 3) / 4, F)) (ω ((m + 1) / 4, G)) := by
  funext i
  fin_cases i <;> rfl

theorem nominal_start (a : ℝ) (j : ℕ) :
    atMark (nominal a) (4 * j) = a ^ j • pair 1 (18 / 5) := by
  rw [atMark_eq, show (4 * j + 3) / 4 = j by omega, show (4 * j + 1) / 4 = j by omega]
  funext i
  fin_cases i <;> rfl

theorem nominal_middle (a : ℝ) (j : ℕ) :
    atMark (nominal a) (4 * j + 1) = a ^ j • pair a (18 / 5) := by
  rw [atMark_eq, show (4 * j + 1 + 3) / 4 = j + 1 by omega,
    show (4 * j + 1 + 1) / 4 = j by omega]
  funext i
  fin_cases i <;> simp [nominal, pow_succ, pair]

theorem planar_support_f (ω : Label → ℝ) (j : ℕ) :
    atMark ω (4 * j + 1) = atMark ω (4 * j + 2) := by
  rw [atMark_eq, atMark_eq, show (4 * j + 1 + 3) / 4 = (4 * j + 2 + 3) / 4 by omega,
    show (4 * j + 1 + 1) / 4 = (4 * j + 2 + 1) / 4 by omega]

theorem planar_support_g (ω : Label → ℝ) (j : ℕ) :
    atMark ω (4 * j + 3) = atMark ω (4 * (j + 1)) := by
  rw [atMark_eq, atMark_eq, show (4 * j + 3 + 3) / 4 = (4 * (j + 1) + 3) / 4 by omega,
    show (4 * j + 3 + 1) / 4 = (4 * (j + 1) + 1) / 4 by omega]

theorem nominal_end (a : ℝ) (j : ℕ) :
    atMark (nominal a) (4 * (j + 1)) = a • atMark (nominal a) (4 * j) := by
  rw [nominal_start, nominal_start, pow_succ', mul_smul]

/-- The five vertices and four edges of the nominal cycle in generation units. -/
theorem four_pairs (a : ℝ) :
    atMark (nominal a) 0 = pair 1 (18 / 5) ∧
    atMark (nominal a) 1 = pair a (18 / 5) ∧
    atMark (nominal a) 2 = pair a (18 / 5) ∧
    atMark (nominal a) 3 = pair a (a * (18 / 5)) ∧
    atMark (nominal a) 4 = pair a (a * (18 / 5)) := by
  have h₀ : atMark (nominal a) 0 = pair 1 (18 / 5) := by simpa using nominal_start a 0
  have h₁ : atMark (nominal a) 1 = pair a (18 / 5) := by simpa using nominal_middle a 0
  have h₄ : atMark (nominal a) 4 = pair a (a * (18 / 5)) := by
    change atMark (nominal a) (4 * (0 + 1)) = _
    rw [nominal_end, h₀]
    funext i
    fin_cases i <;> simp [pair]
  exact ⟨h₀, h₁, (planar_support_f _ 0).symm.trans h₁,
    (planar_support_g _ 0).trans h₄, h₄⟩

/-- The repeated source uses exactly the same physical trajectory in
rescaled time when the frequency factors are nominal. -/
theorem repeated_source (β a : ℝ) (z : State (Fin 2)) (j : ℕ) (t : ℝ) :
    flow β (atMark (nominal a) (4 * (j + 1))) z t =
    flow β (atMark (nominal a) (4 * j)) z (a * t) := by
  rw [nominal_end, flow_dilate]

def embedMark (m : ℕ) (S : Finset Label) (hS : supportAt m ⊆ S) : Fin 2 ↪ ↥S where
  toFun i := ⟨vertex m i, hS (vertex_mem m i)⟩
  inj' := fun _ _ h => vertex_injective m (congrArg Subtype.val h)

def onSupport (ω : Label → ℝ) (S : Finset Label) (i : ↥S) : ℝ := ω i.val

theorem flow_on_support (ω : Label → ℝ) (S : Finset Label) {m : ℕ} (hS : supportAt m ⊆ S)
    (β : ℝ) (z : State (Fin 2)) (t : ℝ) :
    flow β (onSupport ω S) (liftState (embedMark m S hS) z) t =
      liftState (embedMark m S hS) (flow β (atMark ω m) z t) :=
  flow_lift _ (fun _ => rfl) _ _ _

theorem same_period (ω : Label → ℝ) {m : ℕ} {β p : ℝ} {z : State (Fin 2)}
    (h : Function.Periodic (flow β (atMark ω m) z) p)
    (S : Finset Label) (hS : supportAt m ⊆ S) :
    Function.Periodic (flow β (onSupport ω S) (liftState (embedMark m S hS) z)) p :=
  periodic_lift _ (fun _ => rfl) h

/-- A period selected on the common support works on both incident edges. -/
theorem shared_period (ω : Label → ℝ) (m : ℕ) {β p : ℝ} {z : State (Fin 2)}
    (h : Function.Periodic (flow β (atMark ω (m+1)) z) p) :
    Function.Periodic (flow β (onSupport ω (activeAt m))
      (liftState (embedMark (m+1) (activeAt m) Finset.subset_union_right) z)) p ∧
    Function.Periodic (flow β (onSupport ω (activeAt (m+1)))
      (liftState (embedMark (m+1) (activeAt (m+1)) Finset.subset_union_left) z)) p :=
  ⟨same_period ω h _ Finset.subset_union_right,
    same_period ω h _ Finset.subset_union_left⟩

end Kirchhoff.Slow.Chain
