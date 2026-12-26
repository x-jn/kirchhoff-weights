module

public import Kirchhoff.Certificate.PhysicalBox
public import Kirchhoff.Certificate.TableRatios
public import Kirchhoff.Dynamics.Lift
public import Kirchhoff.Dynamics.Passive
public import Kirchhoff.Dynamics.WordPath

@[expose] public section

/-!
# Physical word integrals

Track a single physical orbit throughout a complete section word. The
section coordinates use a fresh sign at every hit. The phase integrals
are invariant under these sign changes, so the finite sum of the computed
row integrals equals the integral on that single orbit. The rotation
parameters then inherit the rational bounds of the checked rows.
-/

noncomputable section

namespace Kirchhoff.Certificate.Physical

open Set Itinerary

/-- The coefficient on the physical trajectory issued from a section point. -/
def along (z : Point) (t : ℝ) : ℝ := c (z, t)

def modeX (z : Point) (i : Fin 2) (t : ℝ) : ℝ := (path z t).1 i

def modeV (z : Point) (i : Fin 2) (t : ℝ) : ℝ := (path z t).2 i

/-- The shear integral from the actual initial section point. -/
def phaseC (z : Point) (T : ℝ) (i : Fin 2) : ℝ :=
  Passive.C (frequencies i) (along z) (modeX z i) (modeV z i) 0 T

/-- The action integral from the actual initial section point. -/
def phaseD (z : Point) (T : ℝ) (i : Fin 2) : ℝ :=
  Passive.D (frequencies i) (along z) (modeX z i) (modeV z i) 0 T

def phaseK (z : Point) (T : ℝ) (i : Fin 2) : ℝ :=
  Passive.K (frequencies i) (along z) (modeX z i) (modeV z i) 0 T

theorem along_continuous (z : Point) : Continuous (along z) :=
  (Modal.contDiff_coeff (1 / 2000) 1).continuous.comp
    (Modal.contDiff_flow (1 / 2000) frequencies (initial z)).continuous

theorem mode_solves (z : Point) (i : Fin 2) (a b : ℝ) :
    Passive.Solves (frequencies i) (along z) (modeX z i) (modeV z i) a b := by
  intro t _
  have h := Modal.hasDerivAt_field_iff.mp (path_deriv z t)
  exact ⟨h.1 i, h.2 i⟩

theorem mode_nonzero {j : Node} {z : Point} (hz : Section.InBox j true z.1 z.2)
    (i : Fin 2) (t : ℝ) : modeX z i t ^ 2 + modeV z i t ^ 2 ≠ 0 := by
  refine (Passive.radius_pos (along_continuous z).continuousOn
    (mode_solves z i 0 t) ?_ t right_mem_uIcc).ne'
  fin_cases i
  · change x (z, 0) ^ 2 + p (z, 0) ^ 2 ≠ 0
    rw [x_zero, p_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact pow_ne_zero _ hz.x_pos.ne'
  · change y (z, 0) ^ 2 + v (z, 0) ^ 2 ≠ 0
    rw [y_zero, v_zero]
    exact ((by norm_num : (0 : ℝ) < (1 / 10) ^ 2).trans hz.high_pair).ne'

/-- Cyclic indexing identifies the endpoint of a word with the beginning
of its next copy. -/
def cycleNode (P : Word) (n : ℕ) : Node :=
  P.nodes[n % P.hits]'(Nat.mod_lt _ P.hits_pos)

theorem cycleNode_mem (P : Word) (n : ℕ) : cycleNode P n ∈ P.nodes :=
  List.mem_of_getElem (l := P.nodes) (i := n % P.hits) (h := Nat.mod_lt _ P.hits_pos) rfl

theorem cycleNode_eq {P : Word} {n : ℕ} (hn : n < P.hits) :
    cycleNode P n = P.nodes[n]'hn := by
  unfold cycleNode
  simp only [Nat.mod_eq_of_lt hn]
  rfl

@[simp] theorem cycleNode_hits (P : Word) : cycleNode P P.hits = cycleNode P 0 := by
  simp [cycleNode]

theorem sum_cycleNode (P : Word) (f : Node → ℝ) :
    (P.nodes.map f).sum = ∑ i ∈ Finset.range P.hits, f (cycleNode P i) := by
  have h : P.nodes = (List.range P.hits).map (cycleNode P) := by
    apply List.ext_getElem (by simp [Word.hits])
    intro i hi hi'
    rw [List.getElem_map, List.getElem_range, cycleNode_eq (P := P) hi]
  calc
    _ = (((List.range P.hits).map (cycleNode P)).map f).sum :=
      congrArg (fun l => (l.map f).sum) h
    _ = _ := by
      rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      rfl

/-- Time elapsed at hit number n on a periodic section word. -/
def elapsed (P : Word) (z : Node → Point) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, time (z (cycleNode P i))

/-- One complete word, before any extra copies needed for physical sign restoration. -/
def duration (P : Word) (z : Node → Point) : ℝ := elapsed P z P.hits

@[simp] theorem elapsed_zero (P : Word) (z : Node → Point) : elapsed P z 0 = 0 := by
  simp [elapsed]

theorem elapsed_succ (P : Word) (z : Node → Point) (n : ℕ) :
    elapsed P z (n + 1) = elapsed P z n + time (z (cycleNode P n)) :=
  Finset.sum_range_succ _ n

theorem duration_eq_sum (P : Word) (z : Node → Point) :
    duration P z = (P.nodes.map (fun j => time (z j))).sum :=
  (sum_cycleNode P (fun j => time (z j))).symm

/-- The data needed for one arc. Each bound concerns the actual modal
trajectory from the given section point, integrated up to its first return. -/
def ArcBounds (j : Node) (z : Point) : Prop :=
  (Table.output j).Cf.Mem (phaseC z (time z) 0) ∧
  (Table.output j).Df.Mem (phaseD z (time z) 0) ∧
  (Table.output j).Cg.Mem (phaseC z (time z) 1) ∧
  (Table.output j).Dg.Mem (phaseD z (time z) 1)

/-- Four projections of the raw row are enough for both modal parameters. -/
theorem arcBounds_of_output {j : Node} {z : Point} {q : Fin 8 → ℝ → ℝ}
    {w : Taylor.State ℝ}
    (hm : EventBox.OutputMem (Table.output j) (Taylor.state q 0) w (Taylor.state q (time z)))
    (he : Taylor.Equations q true)
    (hx : ∀ t, q 0 t = x (z, t)) (hy : ∀ t, q 1 t = y (z, t))
    (hp : ∀ t, deriv (q 0) t = p (z, t)) (hv : ∀ t, deriv (q 1) t = Physical.q (z, t)) :
    ArcBounds j z := by
  have hc : Taylor.c q = along z := by
    ext t
    rw [Taylor.c, hx, hy, along, c_eq]
    ring
  have hX (i : Fin 2) : q (Taylor.base i) = modeX z i := by
    ext t
    fin_cases i
    · exact hx t
    · exact hy t
  have hV (i : Fin 2) : (fun t => deriv (q (Taylor.base i)) t / Taylor.h i) = modeV z i := by
    ext t
    fin_cases i
    · change deriv (q 0) t / 1 = p (z, t)
      rw [hp, div_one]
    · change deriv (q 1) t / (18 / 5) = v (z, t)
      rw [hv, Physical.q, mul_div_cancel_left₀ _ (by norm_num : (18 / 5 : ℝ) ≠ 0)]
  have hh (i : Fin 2) : Taylor.h i = frequencies i := by fin_cases i <;> rfl
  have hC (i : Fin 2) : EventBox.arcC q (time z) i = phaseC z (time z) i := by
    rw [EventBox.arcC, hV, hX, hc, hh]
    rfl
  have hD (i : Fin 2) : EventBox.arcD q (time z) i = phaseD z (time z) i := by
    rw [EventBox.arcD, hV, hX, hc, hh]
    rfl
  simpa only [hC, hD, ArcBounds] using hm.integrals he

/-- Specialize the enclosure to the eight rows obtained by differentiating
the actual flow on the section. -/
theorem arcBounds_of_orbit {j : Node} {z : Point} {w : Taylor.State ℝ}
    (hm : EventBox.OutputMem (Table.output j)
      (Taylor.state (Section.orbit j z.1 z.2) 0) w
      (Taylor.state (Section.orbit j z.1 z.2) (time z))) : ArcBounds j z :=
  arcBounds_of_output hm (Section.orbit_equations j z.1 z.2 true)
    (Section.orbit_x j z.1 z.2) (Section.orbit_y j z.1 z.2)
    (Section.orbit_p j z.1 z.2) (Section.orbit_q j z.1 z.2)

/-- A certified event window identifies the same time as the physical section. -/
theorem arcBounds_of_trace {j : Node} {z : Point} {w : Taylor.State ℝ} {t : ℝ}
    (ht : EventBox.IsReturn (trace j z) t)
    (hm : EventBox.OutputMem (Table.output j) (trace j z 0) w (trace j z t)) :
    ArcBounds j z := by
  rw [← time_eq_of_trace ht] at hm
  exact arcBounds_of_orbit hm

/-! ## Lifting an entire word to a physical trajectory -/

/-- A point in the certified integration box at each visited node. -/
def Boxed (P : Word) (z : Node → Point) : Prop :=
  ∀ j ∈ P.nodes, Section.InBox j true (z j).1 (z j).2

/-- The true section equations, including the last-to-first edge. -/
def Closes (P : Word) (z : Node → Point) : Prop :=
  ∀ (n : ℕ) (hn : n < P.hits),
    returnMap (P.nodes[n]'hn) (z (P.nodes[n]'hn)) = z (cycleNode P (n + 1))

/-- The product acts on both components of each mode. -/
def cumulativeSigns (P : Word) (n : ℕ) : Fin 2 → ℝ :=
  ∏ k ∈ Finset.range n, signs (cycleNode P k)

theorem cumulativeSigns_succ (P : Word) (n : ℕ) :
    cumulativeSigns P (n + 1) = cumulativeSigns P n * signs (cycleNode P n) :=
  Finset.prod_range_succ _ n

theorem cumulativeSigns_sq (P : Word) (n : ℕ) (i : Fin 2) :
    cumulativeSigns P n i ^ 2 = 1 := by
  induction n with
  | zero => simp [cumulativeSigns]
  | succ n ih => rw [cumulativeSigns_succ, Pi.mul_apply, mul_pow, ih, signs_sq, one_mul]

variable {P : Word} {z : Node → Point}

theorem Boxed.at_index (hz : Boxed P z) (n : ℕ) :
    Section.InBox (cycleNode P n) true (z (cycleNode P n)).1 (z (cycleNode P n)).2 :=
  hz _ (cycleNode_mem P n)

theorem Closes.at_index (hnext : Closes P z) {n : ℕ} (hn : n < P.hits) :
    returnMap (cycleNode P n) (z (cycleNode P n)) = z (cycleNode P (n + 1)) := by
  rw [cycleNode_eq hn]
  exact hnext n hn

theorem duration_pos (hz : Boxed P z) : 0 < duration P z := by
  exact Finset.sum_pos (fun n _ => (time_spec (z := z (cycleNode P n)) (hz.at_index n)).1)
    ⟨0, Finset.mem_range.mpr P.hits_pos⟩

/-- Continuation through each marked crossing. The equality holds also
between hits and follows from covariance of the physical flow. -/
theorem path_elapsed (hz : Boxed P z) (hnext : Closes P z)
    {n : ℕ} (hn : n ≤ P.hits) (t : ℝ) :
    path (z (cycleNode P 0)) (elapsed P z n + t) =
      Modal.reflectPairs (cumulativeSigns P n) (path (z (cycleNode P n)) t) := by
  induction n generalizing t with
  | zero =>
    rw [elapsed_zero, zero_add]
    ext i <;> simp [Modal.reflectPairs, cumulativeSigns]
  | succ n ih =>
    have hn' : n < P.hits := hn
    rw [elapsed_succ, add_assoc, ih hn'.le, path_continue (z := z (cycleNode P n))
      (hz.at_index n), hnext.at_index hn', ← Modal.reflect_mul, cumulativeSigns_succ]

/-- The full word returns with its accumulated signs. -/
theorem path_duration (hz : Boxed P z) (hnext : Closes P z) :
    path (z (cycleNode P 0)) (duration P z) =
      Modal.reflectPairs (cumulativeSigns P P.hits) (initial (z (cycleNode P 0))) := by
  simpa only [duration, add_zero, cycleNode_hits, path_zero] using
    path_elapsed hz hnext le_rfl 0

theorem physical_period (hz : Boxed P z) (hnext : Closes P z) :
    Function.Periodic (path (z (cycleNode P 0))) (2 * duration P z) :=
  Modal.periodic_of_signed (cumulativeSigns_sq P P.hits) (path_duration hz hnext)

/-! ## The integral on one resumed arc -/

/-- Restarting at a marked section can only change signs. The two integrals
computed on this restarted arc coincide with the corresponding integrals
on the original, unbroken solution. -/
theorem arc_integrals (hz : Boxed P z) (hnext : Closes P z)
    {n : ℕ} (hn : n < P.hits) (i : Fin 2) :
    let z₀ := z (cycleNode P 0)
    let zₙ := z (cycleNode P n)
    phaseC zₙ (time zₙ) i = Passive.C (frequencies i) (along z₀) (modeX z₀ i) (modeV z₀ i)
        (elapsed P z n) (elapsed P z (n + 1)) ∧
    phaseD zₙ (time zₙ) i = Passive.D (frequencies i) (along z₀) (modeX z₀ i) (modeV z₀ i)
        (elapsed P z n) (elapsed P z (n + 1)) := by
  intro z₀ zₙ
  have hs := cumulativeSigns_sq P n i
  have hc : (fun t => along z₀ (elapsed P z n + t)) = along zₙ := by
    ext t
    change Modal.coeff (1 / 2000) (path (z (cycleNode P 0)) (elapsed P z n + t)) = _
    rw [path_elapsed hz hnext hn.le, Modal.coeff_reflect (cumulativeSigns_sq P n)]
    rfl
  have hx : (fun t => cumulativeSigns P n i * modeX z₀ i (elapsed P z n + t)) =
      modeX zₙ i := by
    ext t
    simp only [modeX, z₀, path_elapsed hz hnext hn.le, Modal.reflectPairs,
      ← mul_assoc, ← sq, hs, one_mul, zₙ]
  have hv : (fun t => cumulativeSigns P n i * modeV z₀ i (elapsed P z n + t)) =
      modeV zₙ i := by
    ext t
    simp only [modeV, z₀, path_elapsed hz hnext hn.le, Modal.reflectPairs,
      ← mul_assoc, ← sq, hs, one_mul, zₙ]
  have hδ : elapsed P z (n + 1) - elapsed P z n = time zₙ := by
    rw [elapsed_succ, add_sub_cancel_left]
  have hC := Passive.C_signed_arc (frequencies i) (elapsed P z n) (elapsed P z (n + 1))
    (along z₀) (modeX z₀ i) (modeV z₀ i) hs
  have hD := Passive.D_signed_arc (frequencies i) (elapsed P z n) (elapsed P z (n + 1))
    (along z₀) (modeX z₀ i) (modeV z₀ i) hs
  rw [hc, hx, hv, hδ] at hC hD
  exact ⟨hC, hD⟩

/-- The integral over a whole word is the sum over its elementary hits,
without division by the length of the word. -/
theorem word_integrals (hz : Boxed P z) (hnext : Closes P z) (i : Fin 2) :
    (P.nodes.map (fun j => phaseC (z j) (time (z j)) i)).sum =
      phaseC (z (cycleNode P 0)) (duration P z) i ∧
    (P.nodes.map (fun j => phaseD (z j) (time (z j)) i)).sum =
      phaseD (z (cycleNode P 0)) (duration P z) i := by
  let z₀ := z (cycleNode P 0)
  have hsum := Passive.word_sums (τ := elapsed P z) (n := P.hits)
    (fun _ _ => (along_continuous z₀).continuousOn)
    (fun _ _ => mode_solves z₀ i _ _)
    (fun _ _ t _ => mode_nonzero (z := z₀) (hz.at_index 0) i t)
  rw [elapsed_zero] at hsum
  rw [sum_cycleNode, sum_cycleNode]
  exact ⟨(Finset.sum_congr rfl (fun n hn =>
    (arc_integrals hz hnext (Finset.mem_range.mp hn) i).1)).trans hsum.1,
    (Finset.sum_congr rfl (fun n hn =>
    (arc_integrals hz hnext (Finset.mem_range.mp hn) i).2)).trans hsum.2⟩

/-- The row-wise fixed-point enclosure gives both strict windows on A. -/
theorem windows_A (hz : Boxed .a z) (hnext : Closes .a z)
    (hrows : ∀ j ∈ Itinerary.A, ArcBounds j (z j)) :
    let z₀ := z (cycleNode .a 0)
    let T := duration .a z
    Table.Window 11711 (phaseC z₀ T 0) (phaseD z₀ T 0) ∧
    Table.Window 2115 (phaseC z₀ T 1) (phaseD z₀ T 1) := by
  dsimp only
  obtain ⟨hc₀, hd₀⟩ := word_integrals hz hnext 0
  obtain ⟨hc₁, hd₁⟩ := word_integrals hz hnext 1
  rw [← hc₀, ← hd₀, ← hc₁, ← hd₁]
  refine ⟨Table.word_A_f (fun j hj => (hrows j hj).1) (fun j hj => (hrows j hj).2.1),
    Table.word_A_g (fun j hj => (hrows j hj).2.2.1) (fun j hj => (hrows j hj).2.2.2)⟩

/-- All ninety hits contribute to each of the strict windows on B. -/
theorem windows_B (hz : Boxed .b z) (hnext : Closes .b z)
    (hrows : ∀ j ∈ Itinerary.B, ArcBounds j (z j)) :
    let z₀ := z (cycleNode .b 0)
    let T := duration .b z
    Table.Window 11733 (phaseC z₀ T 0) (phaseD z₀ T 0) ∧
    Table.Window 2090 (phaseC z₀ T 1) (phaseD z₀ T 1) := by
  dsimp only
  obtain ⟨hc₀, hd₀⟩ := word_integrals hz hnext 0
  obtain ⟨hc₁, hd₁⟩ := word_integrals hz hnext 1
  rw [← hc₀, ← hd₀, ← hc₁, ← hd₁]
  refine ⟨Table.word_B_f (fun j hj => (hrows j hj).1) (fun j hj => (hrows j hj).2.1),
    Table.word_B_g (fun j hj => (hrows j hj).2.2.1) (fun j hj => (hrows j hj).2.2.2)⟩

/-! ## Signs of the two words and the full physical period -/

theorem cumulativeSigns_low (P : Word) (n : ℕ) :
    cumulativeSigns P n 0 = (-1 : ℝ) ^ n := by
  induction n with
  | zero => simp [cumulativeSigns]
  | succ n ih =>
    rw [cumulativeSigns_succ, Pi.mul_apply, ih, signs_low, pow_succ]

private theorem high_prefix (n : ℕ) (hn : n ≤ 89) :
    cumulativeSigns .b n 1 = (-1 : ℝ) ^ n := by
  induction n with
  | zero => simp [cumulativeSigns]
  | succ n ih =>
    have hr : n < Word.b.hits := by rw [Word.hits_b]; omega
    have hi : (cycleNode .b n).val < 90 := by
      rw [cycleNode_eq hr]
      erw [Word.val_node .b n hr]
      simp only [reduceCtorEq, ↓reduceIte]
      omega
    rw [cumulativeSigns_succ, Pi.mul_apply, ih (by omega), signs_high,
      Event.highSign_before hi, pow_succ]

/-- The final extra flip in B changes its signed high return from positive
to negative. The low return has opposite signs on the two words. -/
theorem word_signs (P : Word) :
    cumulativeSigns P P.hits 0 = (if P = .a then -1 else 1) ∧
    cumulativeSigns P P.hits 1 = -1 := by
  constructor
  · rw [cumulativeSigns_low]
    cases P <;> norm_num
  · cases P with
    | a =>
      have hi : (cycleNode .a 0).val = 0 := rfl
      rw [Word.hits_a]
      change cumulativeSigns .a (0 + 1) 1 = -1
      rw [cumulativeSigns_succ, Pi.mul_apply,
        signs_high, hi, Event.highSign_before (by decide : 0 < 90)]
      simp [cumulativeSigns]
    | b =>
      have hi : (cycleNode .b 89).val = 90 := by
        rw [cycleNode_eq (by simp : 89 < Word.b.hits)]
        erw [Word.val_node .b 89 (by simp [Word.nodes])]
        simp
      rw [Word.hits_b, show 90 = 89 + 1 by rfl, cumulativeSigns_succ, Pi.mul_apply,
        high_prefix 89 le_rfl, signs_high, hi, Event.highSign_exit]
      norm_num

/-- One signed word is not already a full return, because its high pair
is nonzero and changes sign. -/
theorem signed_endpoint_ne (hz : Boxed P z) (hnext : Closes P z) :
    path (z (cycleNode P 0)) (duration P z) ≠ initial (z (cycleNode P 0)) := by
  let z₀ := z (cycleNode P 0)
  intro h
  have he := (path_duration hz hnext).symm.trans h
  have hx := congrArg (fun u : Modal.State (Fin 2) => u.1 1) he
  have hv := congrArg (fun u : Modal.State (Fin 2) => u.2 1) he
  simp only [Modal.reflectPairs, (word_signs P).2, neg_one_mul] at hx hv
  apply mode_nonzero (z := z₀) (hz.at_index 0) 1 0
  have hx' : (initial z₀).1 1 = 0 := by dsimp [z₀]; linarith only [hx]
  have hv' : (initial z₀).2 1 = 0 := by dsimp [z₀]; linarith only [hv]
  simp [modeX, modeV, path_zero, hx', hv']

theorem signed_shift (hz : Boxed P z) (hnext : Closes P z) (t : ℝ) :
    path (z (cycleNode P 0)) (t + duration P z) =
      Modal.reflectPairs (cumulativeSigns P P.hits) (path (z (cycleNode P 0)) t) := by
  rw [add_comm]
  simpa only [duration, cycleNode_hits] using path_elapsed hz hnext le_rfl t

theorem coefficient_periodic (hz : Boxed P z) (hnext : Closes P z) :
    Function.Periodic (along (z (cycleNode P 0))) (duration P z) := by
  intro t
  unfold along c G
  rw [signed_shift hz hnext, Modal.coeff_reflect (cumulativeSigns_sq P P.hits)]

/-- Taking any number of copies, in particular the two copies restoring the
physical signs, preserves the value of the rotation parameter. -/
theorem phaseK_repeat (hz : Boxed P z) (hnext : Closes P z)
    {n : ℕ} (hn : 0 < n) (i : Fin 2) :
    phaseK (z (cycleNode P 0)) (n * duration P z) i =
      phaseK (z (cycleNode P 0)) (duration P z) i := by
  let z₀ := z (cycleNode P 0)
  have hx (t : ℝ) : modeX z₀ i (t + duration P z) =
      cumulativeSigns P P.hits i * modeX z₀ i t := by
    unfold modeX z₀
    rw [signed_shift hz hnext]
    rfl
  have hv (t : ℝ) : modeV z₀ i (t + duration P z) =
      cumulativeSigns P P.hits i * modeV z₀ i t := by
    unfold modeV z₀
    rw [signed_shift hz hnext]
    rfl
  simpa only [phaseK, zero_add, z₀] using Passive.K_repeat hn (duration_pos hz).ne'
    (along_continuous z₀).continuousOn (mode_solves z₀ i 0 _)
    (fun t _ => mode_nonzero (z := z₀) (hz.at_index 0) i t)
    (coefficient_periodic hz hnext) (cumulativeSigns_sq P P.hits i) hx hv

/-! ## Interpretation by the actual passive transfer -/

/-- At an active frequency the signed monodromy is a shear. This formula
applies to every input column, with no normalization condition. -/
theorem signed_transfer (hz : Boxed P z) (hnext : Closes P z)
    (i : Fin 2) (w : ℝ × ℝ) :
    let z₀ := z (cycleNode P 0)
    let X := (initial z₀).1 i
    let V := (initial z₀).2 i
    cumulativeSigns P P.hits i •
        Modal.passiveTransfer (1 / 2000) frequencies (initial z₀) (frequencies i) (duration P z) w =
      w + ((X * w.2 - V * w.1) * phaseC z₀ (duration P z) i) • (X, V) := by
  intro z₀ X V
  have hx : modeX z₀ i (duration P z) =
      cumulativeSigns P P.hits i * modeX z₀ i 0 := by
    unfold modeX z₀
    rw [path_duration hz hnext, path_zero]
    rfl
  have hv : modeV z₀ i (duration P z) =
      cumulativeSigns P P.hits i * modeV z₀ i 0 := by
    unfold modeV z₀
    rw [path_duration hz hnext, path_zero]
    rfl
  have he := Passive.shear_arbitrary (along_continuous z₀).continuousOn
    (mode_solves z₀ i 0 (duration P z))
    (Modal.passiveColumn_solves (1 / 2000) frequencies (initial z₀)
      (frequencies i) w 0 (duration P z))
    (mode_nonzero (z := z₀) (hz.at_index 0) i 0)
    (cumulativeSigns_sq P P.hits i) hx hv
  simp only [Passive.det, Modal.passiveColumn_zero, modeX, modeV, path_zero] at he
  rw [Modal.passiveTransfer_apply]
  exact Prod.ext he.1 he.2

/-- The low coordinate starts at zero velocity. The upper-right transfer
entry therefore determines its whole shear integral. -/
theorem phaseC_low (hz : Boxed P z) (hnext : Closes P z) :
    let z₀ := z (cycleNode P 0)
    phaseC z₀ (duration P z) 0 =
      cumulativeSigns P P.hits 0 *
        (Modal.passiveTransfer (1 / 2000) frequencies (initial z₀)
          (frequencies 0) (duration P z) (0, 1)).1 / (initial z₀).1 0 ^ 2 := by
  intro z₀
  have hx : (initial z₀).1 0 ≠ 0 := (hz.at_index 0).x_pos.ne'
  have hv : (initial z₀).2 0 = 0 := rfl
  have he := congrArg Prod.fst (signed_transfer hz hnext 0 (0, 1))
  change cumulativeSigns P P.hits 0 *
    (Modal.passiveTransfer (1 / 2000) frequencies (initial z₀)
      (frequencies 0) (duration P z) (0, 1)).1 =
    0 + (((initial z₀).1 0 * 1 - (initial z₀).2 0 * 0) *
      phaseC z₀ (duration P z) 0) * (initial z₀).1 0 at he
  rw [eq_div_iff (pow_ne_zero 2 hx), he, hv]
  ring

end Kirchhoff.Certificate.Physical
