module

public import Weights.PhaseArbitraryLower

@[expose] public section

/-!
# Simultaneous cap for the nominal and realized frequencies

One may enlarge the fixed frequency cap before choosing the waits.
The stronger majorant then applies on the smaller original range.
Neither the waiting arrays nor the loss estimates change.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Filter
variable {a A B ϑ : ℝ} {g : ℝ → ℝ} {V S H : ℝ → ℕ → ℝ}

theorem WaitFamily.restrict_cap (w : WaitFamily a B ϑ g V S H) (h : A ≤ B) :
    WaitFamily a A ϑ g V S H := by
  refine ⟨w.toFamily,w.nonneg,w.positive,w.exponent,w.short,?_⟩
  filter_upwards [w.majorant,w.schedules] with R hg hR
  intro j x hx hu
  exact hg j x hx (hu.trans (mul_le_mul_of_nonneg_right h
    (Damping.Waits.freq_pos hR.rpos hR.apos j).le))

end Kirchhoff.Unified.Stage

namespace Damping.Clusters.Certified
variable {γ φ : ℝ → ℝ}

def paperCap (s : Certified γ φ) := max s.A (2 + s.a * (18/5 * s.hi))

theorem original_cap (s : Certified γ φ) : s.A ≤ s.paperCap := le_max_left ..
theorem paper_cap (s : Certified γ φ) : 2 + s.a * (18/5 * s.hi) ≤ s.paperCap :=
  le_max_right ..

end Damping.Clusters.Certified

namespace Kirchhoff.Weights.Phase.Atomic

open Cascade Cascade.Factors Coupled Unified Damping.Clusters Filter Set
open Stage.Restore (profileConstant profileConstant_pos)

variable {γ φ g : ℝ → ℝ} {s : Certified γ φ} {p K : ℕ} [NeZero p] {z : Param p}
    {μ d T ϑ : ℝ} {V S H : ℝ → ℕ → ℝ}

local notation "β₀" => (1/2000 : ℝ)
local notation "E₀" => (1001/2000 : ℝ)
local notation "B₀" => profileConstant s.a s.A β₀ E₀
local notation "Ω₀" => Ω s.a 1 (18/5) (factors z)
local notation "rate₀" R => Stage.count (width K) * Stage.total s.a R (V R) (H R)

theorem fixed_cap (w : Stage.WaitFamily s.a s.paperCap ϑ g V S H)
    (hμ : 0 < μ) (hz : s.Selected μ K z) (hd : 0 < d) (hT : 0 < T)
    (hs : ∀ᶠ R : ℝ in atTop, ArbitrarySolverAt s μ K z d T R g (V R) (S R) (H R)) :
    ∀ᶠ R : ℝ in atTop, ∃ (Q : Damping.Terminal.Approximation β₀ E₀ g) (e : Label ↪ ℕ),
      (∀ i, |freq (e i) - R * Ω₀ i| ≤ 1/2) ∧
      Q.LabelBound e R s.a s.lo s.paperCap μ 4 (H R) ∧
      (∀ m i, i ∈ activeAt m → freq (e i) ≤ s.paperCap * Damping.Waits.freq R s.a (m/4)) ∧
      (∀ N, Q.finish N ≤ T * (rate₀ R)) ∧
      ∀ N : ℕ, 0 < N → ∀ t ∈ Icc 0 (Q.finish N),
        E₀ - 4 * Damping.Arcs.ceiling B₀ * T * (rate₀ R) ≤
          Kirchhoff.modalEnergy β₀ (Q.X N) (Q.V N) t := by
  have h := fixed_envelope (w.restrict_cap s.original_cap) hμ hz hd hT hs
  filter_upwards [h,w.schedules,s.windows 1] with R hR hw hr
  obtain ⟨Q,e,he,⟨hinj,hlim,hoff,htail⟩,ht,hcost⟩ := hR
  have hu (j : ℕ) : s.A * Damping.Waits.freq R s.a j ≤
      s.paperCap * Damping.Waits.freq R s.a j :=
    mul_le_mul_of_nonneg_right s.original_cap (Damping.Waits.freq_pos hw.rpos hw.apos j).le
  refine ⟨Q,e,he,⟨hinj,fun i => ⟨(hlim i).1,(hlim i).2.trans (hu _)⟩,hoff,htail⟩,
    ?_,ht,hcost⟩
  have hreading := hr.2 p (factors z) hz.chosen.box_mem (carrier e) (carrier e)
    (fun i => (he i).trans (by norm_num)) (fun i => by simp)
  exact fun m i hi => (hreading.2.1 m i hi).trans (hu _)

end Kirchhoff.Weights.Phase.Atomic
