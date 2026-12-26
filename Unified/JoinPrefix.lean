module

public import Unified.JoinApprox
public import Unified.JoinArc
public import Unified.JoinPacket
public import Unified.JoinSmall

@[expose] public section

/-! # Compactness inputs from scaled returns and node estimates -/

noncomputable section
namespace Kirchhoff.Unified.Join
open Cascade Filter Set Duration Damping.Arcs
open Damping.Waits (cutoff nodeGen middle)

variable {a R c T K β E L α μ B : ℝ} {γ : ℝ → ℝ}
    {U S H : ℕ → ℝ} {p : ℕ → ℕ} {W : ℕ} {e : Label ↪ ℕ}

def dataBound (B μ : ℝ) (H : ℕ → ℝ) (i : Label) :=
  if 1 ≤ i.1 ∧ i ≠ (1,.F) then B * Real.exp (-μ * H (i.1 - 1)) else 2

/-- Finite estimates still to be obtained from the shooting construction. -/
structure FiniteEstimates (a R c T K α E μ B : ℝ) (U S H : ℕ → ℝ) (p : ℕ → ℕ)
    (C : Family e β γ (boundary S H p)) : Prop where
  initial : ∀ N, 0 < N → (C N).level 0 0 = E
  durations : ∀ N s, s < boundary S H p N → (C N).D s ∈ Icc c T
  units : ∀ N s, s < boundary S H p N →
    (C N).L s = Damping.Waits.freq R a (nodeGen S H p s)
  windows : ∀ N s, s < boundary S H p N → (C N).Profile K (Stage.radius a R U S H p s) s
  passive_nodes : ∀ N m, m < 4*N → ∀ s ∈ Finset.Ico (middle S H p m) (middle S H p (m+1)),
    ∀ i ∈ (C N).I, i ∉ activeAt m →
      amp ((C N).x s i 0) ((C N).v s i 0) ≤ cutoff α S i.1
  prepared : ∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) → ∀ᶠ N in atTop, i ∈ (C N).I →
    (C N).x 0 i 0 ^ 2 + (C N).v 0 i 0 ^ 2 ≤ (B * Real.exp (-μ * H (i.1-1)))^2

namespace FiniteEstimates
variable {C : Family e β γ (boundary S H p)} (g : FiniteEstimates a R c T K α E μ B U S H p C)

include g

theorem initial_estimate (hβ : β ∈ Ioc 0 (1/2)) (hE : E = β+1/2) (i : Label) :
    ∀ᶠ N in atTop, i ∈ (C N).I →
        (C N).x 0 i 0 ^ 2 + (C N).v 0 i 0 ^ 2 ≤ dataBound B μ H i ^ 2 := by
  by_cases h : 1 ≤ i.1 ∧ i ≠ (1,.F)
  · rw [dataBound, ite_eq_left h]
    exact g.prepared _ h.1 h.2
  rw [dataBound, ite_eq_right h]
  filter_upwards [eventually_gt_atTop 0] with N hn hi
  exact Chain.start_pair hβ hE (g.initial N hn) hi

theorem durations_between (h : Stage.Schedule a R U S H) (hp : Stage.Allowed S H W p)
    (hc : 0 < c) (hT : 0 < T) (N j : ℕ) (hj : j < N) :
    spans (boundary S H p) (C N).step N j ∈ Icc (lo R a c j) (hi R a T W U H j) := by
  refine duration_bounds h hp hc hT hj ?_
  intro s hs
  have hf := (freq_positive h (nodeGen S H p s)).le
  rw [(C N).step_eq hs, g.units N s hs]
  have ht := g.durations N s hs
  exact ⟨div_le_div_of_nonneg_right ht.1 hf, div_le_div_of_nonneg_right ht.2 hf⟩

theorem cost (h : Stage.Schedule a R U S H) (hp : Stage.Allowed S H W p)
    (hK : 0 ≤ K) (hT : 0 < T) (N : ℕ) :
    start (C N).paid (boundary S H p N) ≤
      4 * ceiling K * T * (Stage.count W * Stage.total a R U H) := by
  have hz := hK.trans (ceiling_ge hK)
  exact paid_bound h hp (by positivity)
    (fun s hs => (g.windows N s hs).pay (g.durations N s hs).2)

theorem throughout (N j : ℕ) (hj : j < N) (s : ℕ)
    (hs : s ∈ Finset.Ico (boundary S H p j) (boundary S H p (j+1)))
    (i : Label) (hi : i ∈ (C N).I) (hpass : i ∉ labels j)
    (t : ℝ) (ht : t ∈ Icc 0 ((C N).D s)) :
    |(C N).x s i t| ≤ envelope (factor (ceiling K) T) α S i ∧
    |(C N).v s i t| ≤ envelope (factor (ceiling K) T) α S i := by
  have hsn := (Finset.mem_Ico.mp hs).2.trans_le ((boundary_strict S H p).monotone hj)
  obtain ⟨m,hm,hsm,hsub⟩ := edge_at hs
  exact (g.windows N s hsn).component (g.durations N s hsn).2 hi
    (g.passive_nodes N m (by omega) s hsm i hi (fun h => hpass (hsub h))) ht

theorem approximation (h : Stage.Schedule a R U S H) (hp : Stage.Allowed S H W p)
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E = β+1/2) (hg : ∀ i, 0 ≤ γ (freq (e i)))
    (hc : 0 < c) (hT : 0 < T) (hK : 0 ≤ K) (hα : 0 < α)
    (hcap : ∀ i, freq (e i) ≤ L * Damping.Waits.freq R a i.1)
    (hpaid : 4 * ceiling K * T * (Stage.count W * Stage.total a R U H) ≤ E/4)
    (hsmall : 2 * (∑' i, envelope (factor (ceiling K) T) α S i ^ 2) ≤ E/4) :
    ∃ Q : Damping.Terminal.Approximation β E γ,
      Q.B = Frequencies.fill e (dataBound B μ H) ∧
      Q.d = (fun N => spans (boundary S H p) (C N).step N) ∧
      Q.X = (fun N => modes e (C N).I (C N).motion.X) ∧
      Q.V = (fun N => modes e (C N).I (C N).motion.V) := by
  have hf := factor_nonneg (hK.trans (ceiling_ge hK)) T
  obtain ⟨Q,hB,_,_,hd,hx,hv⟩ := of_chains e C hβ hE hg
    (boundary_strict S H p) (boundary_zero S H p)
    (l := lo R a c) (fun j => div_pos hc (freq_positive h j))
    (hi_sum h T W) (g.durations_between h hp hc hT)
    g.initial (fun N _ => (g.cost h hp hK hT N).trans hpaid)
    (high_labels e) (envelope_nn hf α S) (rapid_envelope e h hα hf hcap)
    hsmall g.throughout (g.initial_estimate hβ hE)
  exact ⟨Q,hB,hd,hx,hv⟩

end FiniteEstimates
end Kirchhoff.Unified.Join
