module

public import Kirchhoff.Dynamics.MarkConjugacy
public import Kirchhoff.Dynamics.Planar

@[expose] public section

/-!
# From signed section words to marked physical returns

A signed itinerary can start at a variable section point. Its clock
is the actual sum of the successive stopping times. Repeating a finite
word cancels all signs on a whole open domain. This gives an identity
of germs at a periodic point, including the derivatives that act on
nearby points in the same itinerary.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Kirchhoff.Nearby

open Certificate Certificate.Symbolic Itinerary Modal.Mark

/-- Successive signed section returns for a prescribed finite itinerary. -/
def wordMap (h : Freq) (p : ℤ → Node) : ℕ → Point → Point
  | 0 => id
  | n + 1 => returnMap h (p n) ∘ wordMap h p n

/-- Elapsed time for the same itinerary. -/
def wordDuration (h : Freq) (p : ℤ → Node) : ℕ → Point → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun y => wordDuration h p n y + time h (wordMap h p n y)

/-- The signs omitted at intermediate section crossings. -/
def wordSigns (p : ℤ → Node) (n : ℕ) : Fin 2 → ℝ :=
  ∏ k ∈ Finset.range n, Physical.signs (p k)

theorem wordSigns_succ (p : ℤ → Node) (n : ℕ) :
    wordSigns p (n + 1) = wordSigns p n * Physical.signs (p n) :=
  Finset.prod_range_succ _ n

theorem wordSigns_sq (p : ℤ → Node) (n : ℕ) (i : Fin 2) : wordSigns p n i ^ 2 = 1 := by
  induction n with
  | zero => simp [wordSigns]
  | succ n ih => rw [wordSigns_succ, Pi.mul_apply, mul_pow, ih, Physical.signs_sq, one_mul]

variable {h : Freq} {z : Point} {p : ℤ → Node} {a : ℤ → Point}

/-- The whole physical domain is invariant. In particular all intermediate
stopping times remain well defined when varying the starting point. -/
theorem first_return_valid (hh : 0 < h 0) (i : Node) (hz : z ∈ Physical.domain) :
    G ((h, z), time h z) =
      Modal.reflectPairs (Physical.signs i) (Physical.initial (returnMap h i z)) ∧
    returnMap h i z ∈ Physical.domain := by
  have ht := time_spec_of_pos hh (z := z) hz
  let u := Modal.reflectPairs (Physical.signs i) (G ((h, z), time h z))
  have hu : Modal.energy (1 / 2000) u = 1001 / 2000 :=
    (Modal.energy_reflect (Physical.signs_sq i) _ _).trans
      ((Modal.energy_flow _ _ _ _).trans (Physical.initial_energy_of_pos (z := z) hz))
  have hp : u.2 0 = 0 := by
    change Physical.signs i 0 * Nearby.p ((h, z), time h z) = 0
    rw [ht.2.1, mul_zero]
  have hx : 0 < u.1 0 := by
    change 0 < -1 * x ((h, z), time h z)
    rw [neg_one_mul]
    exact neg_pos.mpr ht.2.2.1
  have he : Physical.initial (returnMap h i z) = u := Physical.initial_highPair u hu hp hx
  constructor
  · rw [he]
    exact (Physical.signs_involution i _).symm
  · change 0 < (Physical.initial (returnMap h i z)).1 0
    rw [he]
    exact hx

theorem wordMap_mem (hh : 0 < h 0) (hz : z ∈ Physical.domain)
    (p : ℤ → Node) (n : ℕ) : wordMap h p n z ∈ Physical.domain := by
  induction n with
  | zero => exact hz
  | succ n ih => exact (first_return_valid hh (p n) ih).2

theorem wordMap_eq (ha : SectionOrbit (returnMap h) p a) (n : ℕ) :
    wordMap h p n (a 0) = a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wordMap, Function.comp_apply, ih, Nat.cast_succ, ha.2]

theorem wordDuration_eq_sum (ha : SectionOrbit (returnMap h) p a) (n : ℕ) :
    wordDuration h p n (a 0) = ∑ k ∈ Finset.range n, time h (a k) := by
  induction n with
  | zero => simp [wordDuration]
  | succ n ih => simp only [wordDuration, ih, wordMap_eq ha, Finset.sum_range_succ]

theorem wordDuration_pos (hh : 0 < h 0)
    (ha : SectionOrbit (returnMap h) p a) {n : ℕ} (hn : 0 < n) :
    0 < wordDuration h p n (a 0) := by
  rw [wordDuration_eq_sum ha]
  exact Finset.sum_pos (fun k _ => (time_spec hh (z := a k) (ha.inBox k)).1)
    ⟨0, Finset.mem_range.mpr hn⟩

theorem G_add (h : Freq) (z : Point) (s t : ℝ) :
    G ((h, z), s + t) = Modal.flow (1 / 2000) h (G ((h, z), s)) t :=
  Modal.flow_add _ _ _ _ _

/-- Continuation at arbitrary phase after the prescribed list of crossings. -/
theorem word_continue (hh : 0 < h 0) (hz : z ∈ Physical.domain)
    (p : ℤ → Node) (n : ℕ) (t : ℝ) :
    G ((h, z), wordDuration h p n z + t) =
      Modal.reflectPairs (wordSigns p n) (G ((h, wordMap h p n z), t)) := by
  induction n generalizing t with
  | zero =>
    rw [wordDuration, zero_add, wordMap, id_eq]
    ext i <;> simp [wordSigns, Modal.reflectPairs]
  | succ n ih =>
    have hc := first_return_valid hh (p n) (wordMap_mem hh hz p n)
    simp only [wordDuration, wordMap, Function.comp_apply]
    rw [add_assoc, ih, G_add, hc.1,
      Modal.flow_reflect (Physical.signs_sq _), ← Modal.reflect_mul, wordSigns_succ]
    rfl

theorem word_endpoint (hh : 0 < h 0) (hz : z ∈ Physical.domain)
    (p : ℤ → Node) (n : ℕ) :
    G ((h, z), wordDuration h p n z) =
      Modal.reflectPairs (wordSigns p n) (Physical.initial (wordMap h p n z)) := by
  simpa only [add_zero, G_zero] using word_continue hh hz p n 0

/-- One doubled return is a full return without reflection. -/
def doubledMap (h : Freq) (p : ℤ → Node) (n : ℕ) : Point → Point :=
  wordMap h p n ∘ wordMap h p n

def doubledTime (h : Freq) (p : ℤ → Node) (n : ℕ) (z : Point) : ℝ :=
  wordDuration h p n z + wordDuration h p n (wordMap h p n z)

theorem doubled_endpoint (hh : 0 < h 0) (hz : z ∈ Physical.domain)
    (p : ℤ → Node) (n : ℕ) :
    G ((h, z), doubledTime h p n z) = Physical.initial (doubledMap h p n z) := by
  rw [doubledTime, word_continue hh hz p n, word_endpoint hh (wordMap_mem hh hz p n),
    Modal.reflect_involution (wordSigns_sq p n)]
  rfl

/-- Joint smoothness at a boxed orbit. Only the reference crossings must
be boxed. No invariance of a full rectangle is used. -/
theorem word_smooth (hh : 0 < h 0) (ha : SectionOrbit (returnMap h) p a) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun w : Freq × Point => wordMap w.1 p n w.2) (h, a 0) ∧
    ContDiffAt ℝ ∞ (fun w : Freq × Point => wordDuration w.1 p n w.2) (h, a 0) := by
  induction n with
  | zero => exact ⟨contDiffAt_snd, contDiffAt_const⟩
  | succ n ih =>
    let F := fun w : Freq × Point => (w.1, wordMap w.1 p n w.2)
    have hf : ContDiffAt ℝ ∞ F (h, a 0) := contDiffAt_fst.prodMk ih.1
    have he : F (h, a 0) = (h, a n) := Prod.ext rfl (wordMap_eq ha n)
    have hs := returnMap_smooth hh (z := a n) (ha.inBox n)
    have ht := (time_smooth hh (z := a n) (ha.inBox n)).1
    rw [← he] at hs ht
    exact ⟨hs.comp (h, a 0) hf, ih.2.add (ht.comp (h, a 0) hf)⟩

theorem word_fixed_smooth (hh : 0 < h 0)
    (ha : SectionOrbit (returnMap h) p a) (n : ℕ) :
    ContDiffAt ℝ ∞ (wordMap h p n) (a 0) ∧ ContDiffAt ℝ ∞ (wordDuration h p n) (a 0) := by
  have hf : ContDiffAt ℝ ∞ (fun y => (h, y)) (a 0) := contDiffAt_const.prodMk contDiffAt_id
  have hs := word_smooth hh ha n
  exact ⟨hs.1.comp _ hf, hs.2.comp _ hf⟩

/-- The derivative is computed in the original high-mode coordinates. -/
theorem fderiv_wordMap (hh : 0 < h 0) (ha : SectionOrbit (returnMap h) p a) (n : ℕ) :
    ⇑(fderiv ℝ (wordMap h p n) (a 0)) =
      Hyperbolic.advance (Planar.linear (returnMap h) p a) n := by
  induction n with
  | zero => rw [wordMap, fderiv_id]; rfl
  | succ n ih =>
    have hi := ((word_fixed_smooth hh ha n).1).differentiableAt (by simp)
    have hj : DifferentiableAt ℝ (returnMap h (p n)) (wordMap h p n (a 0)) := by
      rw [wordMap_eq ha]
      have hf : ContDiffAt ℝ ∞ (fun y => (h, y)) (a n) := contDiffAt_const.prodMk contDiffAt_id
      exact ((returnMap_smooth hh (z := a n) (ha.inBox n)).comp _ hf).differentiableAt (by simp)
    rw [wordMap, fderiv_comp _ hj hi, wordMap_eq ha, Hyperbolic.advance, ← ih]
    rfl

theorem wordMap_fixed (ha : SectionOrbit (returnMap h) p a) {n : ℕ}
    (hper : Function.Periodic a (n : ℤ)) : wordMap h p n (a 0) = a 0 := by
  rw [wordMap_eq ha]
  simpa only [zero_add] using hper 0

theorem doubledMap_fixed (ha : SectionOrbit (returnMap h) p a) {n : ℕ}
    (hper : Function.Periodic a (n : ℤ)) : doubledMap h p n (a 0) = a 0 := by
  rw [doubledMap, Function.comp_apply, wordMap_fixed ha hper, wordMap_fixed ha hper]

theorem doubledTime_eq (ha : SectionOrbit (returnMap h) p a) {n : ℕ}
    (hper : Function.Periodic a (n : ℤ)) :
    doubledTime h p n (a 0) = 2 * wordDuration h p n (a 0) := by
  rw [doubledTime, wordMap_fixed ha hper, two_mul]

theorem doubled_smooth (hh : 0 < h 0) (ha : SectionOrbit (returnMap h) p a)
    {n : ℕ} (hper : Function.Periodic a (n : ℤ)) :
    ContDiffAt ℝ ∞ (doubledMap h p n) (a 0) ∧
      ContDiffAt ℝ ∞ (doubledTime h p n) (a 0) := by
  obtain ⟨hm, ht⟩ := word_fixed_smooth hh ha n
  constructor
  · apply ContDiffAt.comp _ _ hm
    rw [wordMap_fixed ha hper]
    exact hm
  · refine ht.add (ContDiffAt.comp _ ?_ hm)
    rw [wordMap_fixed ha hper]
    exact ht

theorem fderiv_doubledMap (hh : 0 < h 0) (ha : SectionOrbit (returnMap h) p a)
    {n : ℕ} (hper : Function.Periodic a (n : ℤ)) :
    ⇑(fderiv ℝ (doubledMap h p n) (a 0)) =
      (Hyperbolic.advance (Planar.linear (returnMap h) p a) n)^[2] := by
  have hd := (word_fixed_smooth hh ha n).1.differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (wordMap h p n) (wordMap h p n (a 0)) := by
    rw [wordMap_fixed ha hper]
    exact hd
  rw [doubledMap, fderiv_comp _ hd' hd, wordMap_fixed ha hper, ← fderiv_wordMap hh ha]
  rfl

/-- The tested word yields a saddle for the derivative of the actual
positive-time physical map on an open section. -/
theorem doubled_saddle (hh : ∀ i, 0 < h i) (ht : Planar.Tested (returnMap h))
    (hp : Itinerary.Path p) (ha : SectionOrbit (returnMap h) p a)
    {n : ℕ} (hn : 0 < n) (hper : Function.Periodic p (n : ℤ)) :
    Hyperbolic.Saddle (fderiv ℝ (doubledMap h p n) (a 0)) := by
  rw [fderiv_doubledMap (hh 0) ha (ht.periodic hp ha hper)]
  exact ht.saddle_iterate (Planar.area hh) hp ha hn hper (by norm_num)

theorem doubled_area (hh : ∀ i, 0 < h i) (ha : SectionOrbit (returnMap h) p a)
    {n : ℕ} (hper : Function.Periodic a (n : ℤ)) :
    Hyperbolic.Area (fderiv ℝ (doubledMap h p n) (a 0)) := by
  rw [fderiv_doubledMap (hh 0) ha hper]
  have hA : Hyperbolic.Area (Hyperbolic.advance (Planar.linear (returnMap h) p a) n) :=
    Hyperbolic.area_advance (fun i => Planar.area hh _ _ (ha.inBox i)) n
  exact fun u v => (hA _ _).trans (hA u v)

open Hyperbolic in
/-- A unit eigenvector would be parallel to both saddle directions.
The determinant pairing excludes this. -/
theorem trivial_saddle_kernel {M : Point → Point} (ha : Area M) (hs : Saddle M)
    (v : Point) (hv : M v = v) : v = 0 := by
  obtain ⟨s, u, r, q, hw, _, hr, hq, hMs, hMu⟩ := hs
  have hr' : r ≠ 1 := by intro h; simp [h] at hr
  have hq' : q ≠ 1 := by intro h; simp [h] at hq
  have hs0 : wedge s v = 0 := by
    have he := ha s v
    rw [hMs, hv, wedge_smul_left] at he
    exact (mul_eq_zero.mp (show (r - 1) * wedge s v = 0 from by
      rw [sub_mul, he, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hr')
  have hu0 : wedge v u = 0 := by
    have he := ha v u
    rw [hMu, hv, wedge_smul_right] at he
    exact (mul_eq_zero.mp (show (q - 1) * wedge v u = 0 from by
      rw [sub_mul, he, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hq')
  simpa only [hw, one_smul, hs0, hu0, zero_smul, add_zero] using wedge_decomp s u v

/-- A periodic itinerary gives a physical period and marked family. The
conjugacy is an identity in a neighbourhood and controls the actual
linearization in both choices of phase. -/
theorem word_conjugacy (hh : ∀ i, 0 < h i) (ht : Planar.Tested (returnMap h))
    (hp : Itinerary.Path p) (ha : SectionOrbit (returnMap h) p a)
    {n : ℕ} (hn : 0 < n) (hper : Function.Periodic p (n : ℤ)) :
    ∃ φ : Phase h (a 0), ∃ b : Branch (0 : Fin 2) 0, ∃ f : b.Family,
      φ.shift (a 0) ∈ Ico 0 (2 * wordDuration h p n (a 0)) ∧
      φ.param (a 0) ∈ b.source ∧ b.time (φ.param (a 0)) = 2 * wordDuration h p n (a 0) ∧
      b.window ⊆ Ioi 0 ∧ b.map (φ.param (a 0)) = φ.map (a 0) ∧ settings h ∈ f.base ∧
      f.point (settings h) = φ.map (a 0) ∧ (fderiv ℝ φ.map (a 0)).IsInvertible ∧
      (b.flight (settings h) ∘ φ.map =ᶠ[𝓝 (a 0)] φ.map ∘ doubledMap h p n) ∧
      fderiv ℝ (b.flight (settings h)) (φ.map (a 0)) ∘L fderiv ℝ φ.map (a 0) =
        fderiv ℝ φ.map (a 0) ∘L fderiv ℝ (doubledMap h p n) (a 0) := by
  have hpa := ht.periodic hp ha hper
  obtain ⟨hd, hτ⟩ := doubled_smooth (hh 0) ha hpa
  have hz : a 0 ∈ Physical.domain := (ha.inBox 0).x_pos
  have hpos : 0 < doubledTime h p n (a 0) := by
    rw [doubledTime_eq ha hpa]
    exact mul_pos two_pos (wordDuration_pos (hh 0) ha hn)
  have hflow : ∀ᶠ y in 𝓝 (a 0), G ((h, y), doubledTime h p n y) =
      Physical.initial (doubledMap h p n y) :=
    (Physical.domain_open.eventually_mem hz).mono fun _ hy => doubled_endpoint (hh 0) hy p n
  have hker := trivial_saddle_kernel (doubled_area hh ha hpa)
    (doubled_saddle hh ht hp ha hn hper)
  obtain ⟨φ, b, f, hφ, hb, hbt, hw, hrest⟩ :=
    periodic_conjugacy (hh 0) hz (hd.differentiableAt (by simp))
      hτ.continuousAt (doubledMap_fixed ha hpa) hpos hflow hker
  rw [doubledTime_eq ha hpa] at hφ hbt
  exact ⟨φ, b, f, hφ, hb, hbt, fun _ hx => (half_pos hpos).trans (hw hx).1, hrest⟩

theorem exists_marked_word (hh : ∀ i, 0 < h i) (ht : Planar.Tested (returnMap h))
    (hp : Itinerary.Path p) (ha : SectionOrbit (returnMap h) p a)
    {n : ℕ} (hn : 0 < n) (hper : Function.Periodic p (n : ℤ)) :
    ∃ q : Params (0 : Fin 2), ∃ b : Branch (0 : Fin 2) 0, q.1 = settings h ∧
      q ∈ b.source ∧ 0 < b.time q ∧ b.map q = q.2 ∧
      ∀ u, fderiv ℝ (b.flight q.1) q.2 u = u → u = 0 := by
  obtain ⟨φ, b, _, _, hb, _, hw, hfix, _, _, _, _, hd⟩ := word_conjugacy hh ht hp ha hn hper
  refine ⟨φ.param (a 0), b, rfl, hb, hw (b.time_mem _ hb), hfix, ?_⟩
  exact φ.transfer_kernel (hh 0) (ha.inBox 0).x_pos hd
    (trivial_saddle_kernel (doubled_area hh ha (ht.periodic hp ha hper))
      (doubled_saddle hh ht hp ha hn hper))

/-- Cartesian coordinates for the linearized return on the one-pair
marked section. -/
def markedLinear (b : Branch (0 : Fin 2) 0) (h : Freq) (q : Marked) :
    Point →ₗ[ℝ] Point :=
  markedPair.symm.toLinearMap.comp
    ((fderiv ℝ (b.flight (settings h)) q).toLinearMap.comp markedPair.toLinearMap)

open Hyperbolic in
theorem saddle_of_conjugacy {M : Point → Point} {N T : Point →ₗ[ℝ] Point}
    (hs : Saddle M) (hi : Function.Injective T) (he : ∀ v, N (T v) = T (M v)) :
    Saddle N := by
  obtain ⟨s, u, r, q, hw, hrq, hr, hq, hMs, hMu⟩ := hs
  have hs' : T s ≠ 0 := by
    intro h
    have : s = 0 := hi (h.trans (map_zero T).symm)
    simp [this] at hw
  have hn : wedge (T s) (T u) ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := wedge_eq_zero hs' h
    have : u = c • s := hi (hc.trans (map_smul T c s).symm)
    simp [this, wedge_smul_right] at hw
  refine ⟨T s, (wedge (T s) (T u))⁻¹ • T u, r, q, ?_, hrq, hr, hq, ?_, ?_⟩
  · rw [wedge_smul_right, inv_mul_cancel₀ hn]
  · rw [he, hMs, map_smul]
  · rw [map_smul, he, hMu, map_smul, smul_comm]

theorem marked_saddle_of_conjugacy {x : Point} {φ : Phase h x}
    {b : Branch (0 : Fin 2) 0} {M : Point →L[ℝ] Point}
    (hs : Hyperbolic.Saddle M) (hi : (fderiv ℝ φ.map x).IsInvertible)
    (he : fderiv ℝ (b.flight (settings h)) (φ.map x) ∘L fderiv ℝ φ.map x =
      fderiv ℝ φ.map x ∘L M) :
    Hyperbolic.Saddle (markedLinear b h (φ.map x)) := by
  let T := markedPair.symm.toLinearMap.comp (fderiv ℝ φ.map x).toLinearMap
  have ht : Function.Injective T := markedPair.symm.injective.comp hi.bijective.1
  apply saddle_of_conjugacy hs ht
  intro v
  change markedPair.symm (fderiv ℝ (b.flight (settings h)) (φ.map x)
    (markedPair (markedPair.symm (fderiv ℝ φ.map x v)))) =
      markedPair.symm (fderiv ℝ φ.map x (M v))
  rw [LinearEquiv.apply_symm_apply]
  exact congrArg markedPair.symm (DFunLike.congr_fun he v)

/-- An arbitrary periodic path at tested settings, in the independent
coordinates of the marked energy section. The period is the actual sum
of the stopping times with both signs restored, measured from a phase
in that same physical orbit. -/
theorem marked_word_saddle (hh : ∀ i, 0 < h i) (ht : Planar.Tested (returnMap h))
    (hp : Itinerary.Path p) (ha : SectionOrbit (returnMap h) p a)
    {n : ℕ} (hn : 0 < n) (hper : Function.Periodic p (n : ℤ)) :
    ∃ b : Branch (0 : Fin 2) 0, ∃ f : b.Family, settings h ∈ f.base ∧
      b.window ⊆ Ioi 0 ∧ b.time (settings h, f.point (settings h)) =
        2 * wordDuration h p n (a 0) ∧
      Hyperbolic.Saddle (markedLinear b h (f.point (settings h))) ∧
      ∃ s ∈ Ico 0 (2 * wordDuration h p n (a 0)),
        start (settings h, f.point (settings h)) = G ((h, a 0), s) := by
  obtain ⟨φ, b, f, hφ, _, hbt, hw, _, hf, he, hi, _, hd⟩ :=
    word_conjugacy hh ht hp ha hn hper
  refine ⟨b, f, hf, hw, ?_⟩
  rw [he]
  exact ⟨hbt, marked_saddle_of_conjugacy (doubled_saddle hh ht hp ha hn hper) hi hd,
    φ.shift (a 0), hφ, φ.start_eq.self_of_nhds⟩

end Kirchhoff.Nearby
