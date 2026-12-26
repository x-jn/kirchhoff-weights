module

public import Damping.SparseRounded
public import Damping.TransferTrial
public import Unified.RestoreClock

@[expose] public section

/-!
# Uniform modal boxes from the selected cap

One cap controls the frequency on its generation and on each active
edge. The reciprocal bound comes from the lower frequency estimate.
All hypotheses of the local modal box and the aperture for remote
subproducts then hold on every finite support simultaneously.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Damping.Waits Filter Set
open scoped Topology

variable {γ φ : ℝ → ℝ} {a R A L β C θ : ℝ} {k : ℕ} {ω : Label → ℝ}
    {U S H : ℕ → ℝ}

structure FrequencyBox (a R β A L C : ℝ) (ω : Label → ℝ) (γ : ℝ → ℝ)
    (U S H : ℕ → ℝ) : Prop where
  boxes : ∀ M m : ℕ, Transfer.Modal.Box a R β A L C U S H Prod.fst ω γ
    (support M) (activeAt m) (m/4)
  labels : ∀ i, Transfer.Modal.Label a R β (max A L) L⁻¹ (ω i) γ U i.1

theorem FrequencyBox.at_node {σ : Type} {p M : ℕ} {cl : Clock σ p M}
    (h : FrequencyBox a R β A L C ω γ U cl.short cl.long) (s : ℕ) :
    Transfer.Modal.Box a R β A L C U cl.short cl.long Prod.fst ω γ
      (support M) (activeAt (cl.owner s)) (nodeGen cl.short cl.long cl.out s) := by
  rw [nodeGen_of_edge _ _ _ (cl.owner_mem s).1 (cl.owner_mem s).2]
  exact h.boxes M _

theorem eventual_boxes (hγ : RegularDamping γ) (ha : 1 < a) (hA : 1 ≤ A)
    (hL : 1 ≤ L) (had : Admissible γ φ a A θ k) :
    ∀ᶠ R in atTop, ∀ β C : ℝ, 0 < β → β ≤ 1 → 1 ≤ C*β → A^2 ≤ C →
      ∀ ω : Label → ℝ, (∀ i, ω i ≤ A * freq R a i.1) → (∀ i, freq R a i.1 ≤ L*ω i) →
        (∀ m i, i ∈ activeAt m → ω i ≤ A * freq R a (m/4)) →
        FrequencyBox a R β A L C ω γ (ups γ R a A) (short γ R a A)
          (long γ φ (tail γ φ) R a A k) := by
  have hf := Family.of_admissible ha had
  have ht := hf.total_tendsto.const_mul L
  rw [mul_zero] at ht
  filter_upwards [hf.schedules,ht.eventually (ge_mem_nhds zero_lt_one),
    eventually_ge_atTop A] with R hw hs hR
  intro β C hβ hβ' hC hsize ω hcap hlo hact
  have hLp := zero_lt_one.trans_le hL
  have hl (i : Label) : L⁻¹ * freq R a i.1 ≤ ω i := (inv_mul_le_iff₀ hLp).mpr (hlo i)
  have hp (i : Label) := (mul_pos (inv_pos.mpr hLp) (freq_pos hw.rpos hw.apos _)).trans_le (hl i)
  have hdrag (i : Label) (j : ℕ) (hc : ω i ≤ A * freq R a j) :
      1 + γ (ω i) ≤ ups γ R a A j :=
    add_le_add le_rfl (hγ.1 (hp i).le ((hp i).le.trans hc) hc)
  constructor
  · intro M m
    exact ⟨hw,hβ,hβ',hC,hA,hL,hsize,hR,hs,fun i _ => hp i,fun i _ => hcap i,
      fun i _ => hlo i,hact m,fun i _ => hγ.2.1 _ (hp i).le,fun i _ => hdrag i⟩
  intro i
  exact ⟨hβ',hA.trans (le_max_left _ _), inv_pos.mpr hLp, hl i,
    (hcap i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (freq_pos hw.rpos hw.apos _).le),
    (hlo i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hp i).le),
    hγ.2.1 _ (hp i).le,hdrag i _ (hcap i)⟩

variable {σ : Type*} {p K : ℕ} [NeZero p] {F : Kirchhoff.Cascade.PassiveRoute.Family σ}
    {z : Param p} {f g lo hi : ℝ}

/-- In the rounded problem the reciprocal constant does not depend on
the scale and is read directly from the lower edge of the ideal box. -/
theorem rounded_boxes (H : Chosen F a f g lo hi K z)
    (hγ : RegularDamping γ) (hA : 1 ≤ A) (had : Admissible γ φ a A θ k) :
    let L := max 1 (f * lo / 2)⁻¹
    ∀ᶠ N : ℕ in atTop, ∀ e : Label ↪ ℕ,
      (∀ i, Kirchhoff.freq (e i) = (Frequencies.ω N (Ω a f g (factors z)) i : ℝ)) →
      (∀ i, Kirchhoff.freq (e i) ≤ A * freq N a i.1) →
      (∀ m i, i ∈ activeAt m → Kirchhoff.freq (e i) ≤ A * freq N a (m/4)) →
      ∀ β C : ℝ, 0 < β → β ≤ 1 → 1 ≤ C*β → A^2 ≤ C →
        FrequencyBox a N β A L C (fun i => Kirchhoff.freq (e i)) γ
          (ups γ N a A) (short γ N a A) (long γ φ (tail γ φ) N a A k) := by
  intro L
  have h : 1 ≤ L := le_max_left _ _
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [H.admissible,ht.eventually (eventual_boxes hγ H.grows hA h had)] with N hn hb
  intro e hω hcap hact β C hβ hβ' hC hsize
  refine hb _ _ hβ hβ' hC hsize _ hcap ?_ hact
  intro i
  have hlow := (hn.shape i (H.bounds i).1 (H.bounds i).2).1
  rw [← hω i] at hlow
  have hp := half_pos (mul_pos H.lower H.low)
  exact ((le_inv_mul_iff₀ hp).mpr hlow).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold Kirchhoff.freq; positivity))

end Damping.Sparse
