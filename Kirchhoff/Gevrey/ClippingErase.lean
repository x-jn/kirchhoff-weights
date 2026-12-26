module

public import Kirchhoff.Gevrey.ClippingRadialFixed

@[expose] public section

/-!
# Removing the extra caps at a fixed point

The hypotheses here only concern a single table: bounded normalized
prefixes, outer-to-far transfer estimates, an upper bound on the
transverse defect and a bound on the corrected endpoint magnitudes.
No lower bound is used. The original clipping floor remains in force.
-/

noncomputable section

namespace Kirchhoff.Cascade.Clipping

open Directions Trial

variable {N K : ℕ} {w : ℕ → ℕ} {s t : Node N w} {i : Mode N}
    {R E F : ℕ → ℝ} {M χ b : ℝ} {T : ℕ → Mode N → Transfer}
    {g : Node N w → Mode N → ℕ → ℝ} {e : Node N w → Mode N → Plane}
    {c : Table N w Pair}

/-- Both outer and physical stamps lie on the passive side of the
anchor. The outer mark is allowed to coincide with the anchor. -/
theorem passive_stamps (hK : 0 < K) (hi : i.val ∉ activeAt (edge s)) :
    (stamp s ≤ stamp (anchor s i) ∧ bandEnd K s i ≤ stamp (anchor s i)) ∨
    (stamp (anchor s i) ≤ stamp s ∧ stamp (anchor s i) ≤ bandEnd K s i) := by
  by_cases hp : edge s < introEdge i.val
  · left
    have h₀ := (stamp_range (anchor s i)).1
    rw [(anchor_past hp).1] at h₀
    have hu : 4 * (i.val.1 - K) ≤ introEdge i.val := by
      unfold introEdge
      cases i.val.2 <;> simp only <;> omega
    rw [bandEnd, ite_eq_left hp]
    exact ⟨(stamp_range s).2.trans (((offset_strictMono w).monotone hp).trans h₀),
      ((offset_strictMono w).monotone hu).trans h₀⟩
  · right
    rw [mem_active_iff] at hi
    have hf : removeEdge i.val < edge s := by omega
    have hs := (stamp_range (anchor s i)).2
    rw [(anchor_future hf).1] at hs
    have he := edge_lt s
    have hm : removeEdge i.val ≤ 4 * i.val.1 + 2 := by
      unfold removeEdge
      cases i.val.2 <;> simp only <;> omega
    have hu : removeEdge i.val + 1 ≤ 4 * min N (i.val.1 + K + 1) := by omega
    rw [bandEnd, ite_eq_right hp]
    exact ⟨hs.trans (((offset_strictMono w).monotone hf).trans (stamp_range s).1),
      hs.trans ((offset_strictMono w).monotone hu)⟩

theorem outer_between (hK : 0 < K) (hi : i.val ∉ activeAt (edge s))
    (hr : stamp s ∉ Set.uIcc (stamp (anchor s i)) (bandEnd K s i)) :
    bandEnd K s i ∈ Set.uIcc (stamp (anchor s i)) (stamp s) := by
  have h := passive_stamps hK hi
  rw [Set.mem_uIcc] at hr ⊢
  omega

/-- External sizes at both introduction and removal. -/
def ExternalBounds (E : ℕ → ℝ) (c : Table N w Pair) : Prop :=
  ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
    i.val ∉ supportAt (chart s) → ‖c s i‖ ≤ E i.val.1

/-- Only the actual far subinterval on this side of this mode is used. -/
def FarBounds (K : ℕ) (T : ℕ → Mode N → Transfer) (F : ℕ → ℝ) : Prop :=
  ∀ s : Node N w, ∀ i : Mode N, i.val ∉ activeAt (edge s) →
    stamp s ∉ Set.uIcc (stamp (anchor s i)) (bandEnd K s i) →
      ∀ v : Pair, ‖move (fun k => T k i) (bandEnd K s i) (stamp s) v‖ ≤ F i.val.1 * ‖v‖

/-- The transverse defect is required only on nonempty bands. -/
def DefectBounds (K : ℕ) (T : ℕ → Mode N → Transfer)
    (g : Node N w → Mode N → ℕ → ℝ) (e : Node N w → Mode N → Plane) (δ : ℝ) : Prop :=
  ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
    i.val ∉ supportAt (chart s) → spanLength (outerStamp K s i) (stamp s) ≠ 0 →
      ‖defect (bandBlock (fun j => T j i) (g s i) (outerStamp K s i) (stamp s))
        (e s i)‖ ≤ δ

theorem raw_bound (hK : 0 < K) (hb : 0 < b) (hbM : b ≤ M)
    (he : ∀ s i, ‖e s i‖ = 1) (hg : ∀ s i j, 1 ≤ g s i j)
    (hd : ∀ j i, (T j i).toContinuousLinearMap.det = 1)
    (hk : PrefixBounds K T g M) (hc : ExternalBounds E c)
    (hF : ∀ j, 1 ≤ F j) (hf : FarBounds (w := w) K T F)
    (hi : i.val ∉ activeAt (edge s)) :
    ‖assign b K T g e c s i‖ ≤ F i.val.1 * (2 * (M/b) * E i.val.1) := by
  obtain ⟨hend, hex⟩ := anchor_external hi
  have hm := anchor_mem s i
  have hp := hb.trans_le hbM
  let y := propagate b (fun j => T j i) (g (anchor s i) i)
    (bandEnd K s i) (stamp (anchor s i)) (e (anchor s i) i) (c (anchor s i) i)
  have hnear : ∀ r ∈ Set.uIcc (stamp (anchor s i)) (bandEnd K s i),
      ‖y r‖ ≤ 2 * (M/b) * E i.val.1 := by
    intro r hr
    unfold y
    rw [← anchor_stamp K hi] at hr ⊢
    exact (propagate_bound hb hbM (he _ _) (A := fun j => T j i) (fun j => hd j i)
      (hg _ _) (hk _ hend i hm hex) hr _).trans
      (mul_le_mul_of_nonneg_left (hc _ hend i hm hex) (by positivity))
  rw [assign_eq_propagate hK, anchor_stamp K hi]
  change ‖y (stamp s)‖ ≤ _
  by_cases hr : stamp s ∈ Set.uIcc (stamp (anchor s i)) (bandEnd K s i)
  · exact (le_mul_of_one_le_left (norm_nonneg _) (hF _)).trans
      (mul_le_mul_of_nonneg_left (hnear _ hr) (zero_le_one.trans (hF _)))
  have hout := outer_between hK hi hr
  have hmove : y (stamp s) = move (fun k => T k i) (bandEnd K s i) (stamp s) (y (bandEnd K s i)) :=
    propagate_far hout _ _ _ _ _
  rw [hmove]
  exact (hf s i hi hr _).trans (mul_le_mul_of_nonneg_left
    (hnear _ Set.right_mem_uIcc) (zero_le_one.trans (hF _)))

theorem RawBounds.of_band_far (hK : 0 < K) (hb : 0 < b) (hbM : b ≤ M)
    (he : ∀ s i, ‖e s i‖ = 1) (hg : ∀ s i j, 1 ≤ g s i j)
    (hd : ∀ j i, (T j i).toContinuousLinearMap.det = 1)
    (hk : PrefixBounds K T g M) (hc : ExternalBounds E c)
    (hF : ∀ j, 1 ≤ F j) (hf : FarBounds (w := w) K T F)
    (hs : ∀ j, F j * (2 * (M/b) * E j) ≤ R j) :
    RawBounds R b K T g e c := by
  intro s i ht
  have hi : i.val ∉ activeAt (edge s) := fun h => ht (by rw [anchor_active h])
  exact (raw_bound hK hb hbM he hg hd hk hc hF hf hi).trans (hs _)

theorem CappedFixed.erase_of_band_far {D : Data N w Pair}
    {T : Table N w Pair → ℕ → Mode N → Transfer}
    {g : Table N w Pair → Node N w → Mode N → ℕ → ℝ}
    {c : Table N w Pair → Table N w Pair} {x : Table N w Pair}
    (h : CappedFixed D χ b K T g e c x)
    (hK : 0 < K) (hχ : 0 < χ) (hb : 0 < b) (hb' : b ≤ 1) (hbM : b ≤ M)
    (hR : ∀ j, 0 < D.R j) (he : ∀ s i, ‖e s i‖ = 1) (hg : ∀ s i j, 1 ≤ g x s i j)
    (hd : ∀ j i, (T x j i).toContinuousLinearMap.det = 1)
    (hk : PrefixBounds K (T x) (g x) M) (hc : ExternalBounds E (c x))
    (hF : ∀ j, 1 ≤ F j) (hf : FarBounds (w := w) K (T x) F)
    (hs : ∀ j, F j * (2 * (M/b) * E j) ≤ D.R j)
    (hdef : DefectBounds K (T x) (g x) e (χ*b)) :
    Fixed b K T g e c x ∧ Clipping.Selected b K (T x) (g x) e (c x) :=
  h.erase hR hχ (RawBounds.of_band_far hK hb hbM he hg hd hk hc hF hf hs)
    (WithinClamp.of_defect hχ hb hb' he hdef)

end Kirchhoff.Cascade.Clipping
