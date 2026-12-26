module

public import Weights.SlowTests
public import Weights.SlowPassive

@[expose] public section

/-!
# Interpreting the new tests on the physical orbits

Saddle gives two independent real eigendirections, with multiplier
moduli on opposite sides of one. The third monodromy has no real
eigendirection. No rate is assumed for a decaying passive solution.
-/

noncomputable section

namespace Kirchhoff.Weights

open Filter Modal Hyperbolic Cascade Slow Slow.Chain Slow.Chain.Pattern
open scoped Topology
open Certificate.Symbolic (AllRows)

namespace NominalTests

theorem no_real_multiplier {A : Plane → Plane} (h : Area A) (ht : |tr A| < 2)
    {v : Plane} (hv : v ≠ 0) (a : ℝ) : A v ≠ a • v := by
  intro he
  have hc := h.cayley v
  rw [he, h.smul, he, smul_smul, smul_smul] at hc
  have hh : a*a = tr A*a - 1 := by
    apply smul_left_injective ℝ hv
    dsimp only
    rw [sub_smul, one_smul]
    exact hc
  have h₂ : tr A ^ 2 < 2 ^ 2 := by
    rw [← sq_abs]
    exact (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mpr ht
  nlinarith only [hh, h₂, sq_nonneg (2*a - tr A)]

variable {w : AllRows} {ε : ℝ} {D : Paired w ε} {M : Marks w ε D.endpoints}
  {P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T}

def monodromy {x : Fin 4 → ℤ → Plane} (M : Marks w ε x) (i : Fin 4) (ρ : ℝ) :=
  passiveTransfer (1/2000) (Pattern.freq ε i) (M.physical i) ρ (M.T (vertexKey ε i))

theorem monodromy_area (M : Marks w ε D.endpoints) (i : Fin 4) (ρ : ℝ) :
    Area (monodromy M i ρ) := passiveTransfer_area _ _ _ _ _

theorem monodromy_trace (M : Marks w ε D.endpoints) (i : Fin 4) (ρ : ℝ) :
    tr (monodromy M i ρ) =
      Hill.trace (Hill.profile (1/2000) (Pattern.freq ε i) (M.physical i))
        (M.T (vertexKey ε i)) ρ :=
  passiveTransfer_trace _ _ _ _ (M.pos _ (mem_of_mem_nhds (M.near i))).le

variable (h : NominalTests M P)

include h

theorem left_saddle : Saddle (monodromy M 0 (dilation ε * (18/5))) := by
  apply (monodromy_area M _ _).saddle_of_trace
  rw [monodromy_trace M]
  exact h.left

theorem right_saddle : Saddle (monodromy M 1 (dilation ε * (18/5))) := by
  apply (monodromy_area M _ _).saddle_of_trace
  rw [monodromy_trace M]
  exact h.right

theorem next_elliptic {v : Plane} (hv : v ≠ 0) (a : ℝ) :
    monodromy M 2 1 v ≠ a • v := by
  refine no_real_multiplier (monodromy_area M 2 1) ?_ hv a
  rw [monodromy_trace M]
  exact h.elliptic

theorem no_solution {x v : ℝ → ℝ}
    (hs : let e := Factors.Profile.nominal (dilation ε) 1 (18/5) 0
      BoundStates.Solves (Factors.profile (1/2000) (Factors.triple e) (CutAssembly.w P e))
        (dilation ε * (18/5)) x v)
    (hl : Tendsto (fun t => (x t,v t)) atBot (𝓝 0))
    (hr : Tendsto (fun t => (x t,v t)) atTop (𝓝 0)) :
    ∀ t, x t = 0 ∧ v t = 0 :=
  h.free.solves hs hl hr

end NominalTests

end Kirchhoff.Weights
