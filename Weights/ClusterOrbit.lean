module

public import Weights.ClusterEnergy
public import Weights.ClusterNarrow
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Recovery of the orbit at a finite-dimensional fixed point

The fixed point only identifies the central coordinates on the section,
with one velocity missing. The endpoint deviations are obtained directly
from the chronological product, including the deviation of the low label.
The scalar energy equation then recovers exactly the missing velocity.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open MeasureTheory

variable {ι : Type*} {K : Kernel Pair} {σ : ι → Param} {r : ι → ℝ}

abbrev Packets (σ : ι → Param) (r : ι → ℝ) :=
  Curves (fun j => Band (σ j) (r j))

def reconstructed (hK : Regular K) (σ : ι → Param) (r : ι → ℝ)
    (z : ι → Pair) (n : ℕ) : Packets σ r :=
  fun j => deviations hK (σ j) (r j) (z j) n

def nextCentral (hK : Regular K) (σ : ι → Param) (n : ℕ) (z : ι → Pair) : ι → Pair :=
  fun j => step hK (σ j) n (z j)

theorem continuous_step (hK : Regular K) (n : ℕ) :
    Continuous (fun p => step hK p n) :=
  continuous_transfer (K := fun _ => K n) (fun _ => hK n) 1

/-- Actual endpoint minus its own central value, before using the
identification with the central pair of the next section. -/
def nextDeviation (hK : Regular K) (n : ℕ) (z : ι → Pair) (h : Packets σ r) : Packets σ r :=
  fun j =>
    ⟨fun p => step hK p n (z j + h j p) - nextCentral hK σ n z j,
      (((continuous_step hK n).comp continuous_subtypeVal).clm_apply
        (continuous_const.add (h j).continuous)).sub continuous_const⟩

theorem reconstructed_centre (hK : Regular K) (z : ι → Pair) (n : ℕ) (j : ι) :
    reconstructed hK σ r z n j ⟨σ j,centre_mem_interval (σ j) (r j)⟩ = 0 :=
  deviation_centre hK _ _ _

theorem nextDeviation_eq (hK : Regular K) (z w : ι → Pair) (n : ℕ)
    (hz : z = fun j => transfer hK (σ j) n (w j)) :
    nextDeviation hK n z (reconstructed hK σ r w n) = reconstructed hK σ r w (n+1) := by
  funext j
  apply ContinuousMap.ext
  intro p
  have h : z j + reconstructed hK σ r w n j p = transfer hK p n (w j) := by
    change z j + (transfer hK p n (w j) - transfer hK (σ j) n (w j)) = _
    rw [hz]
    abel
  change step hK p n (z j + reconstructed hK σ r w n j p) - step hK (σ j) n (z j) =
    transfer hK p (n+1) (w j) - transfer hK (σ j) (n+1) (w j)
  rw [h,hz]
  rfl

variable (ν : ∀ j, Measure (Band (σ j) (r j))) [∀ j, IsProbabilityMeasure (ν j)]

theorem sign_shifted {θ v : ℝ} {h : Packets σ r} {low : ι}
    (hθ : θ^2 = 1) (hv : ‖h low‖ ≤ θ*v) :
    0 ≤ θ * (v + meanV ν low h) := by
  have hθ' : |θ| = 1 := by rw [← Real.sqrt_sq_eq_abs, hθ, Real.sqrt_one]
  have hm : |θ * meanV ν low h| ≤ θ*v := by
    rw [abs_mul, hθ', one_mul]
    exact (meanV_bound ν low h).trans hv
  linarith [(abs_le.mp hm).1]

variable [Fintype ι]

/-- Equation orbith for every label and every parameter of its closed
band. The inputs at an endpoint are the section equations for all
but one central velocity, the energy equation, and the two crossing
signs with their margins. -/
theorem orbith {β : ℝ} {N : ℕ} (hK : Regular K) (z : ℕ → ι → Pair)
    (low : ℕ → ι) (θ : ℕ → ℝ)
    (hx : ∀ n < N, (z (n+1) (low n)).1 = (nextCentral hK σ n (z n) (low n)).1)
    (hz : ∀ n < N, ∀ j, j ≠ low n → z (n+1) j = nextCentral hK σ n (z n) j)
    (he : ∀ n < N, energy ν β (z (n+1)) (reconstructed hK σ r (z 0) (n+1)) =
      energy ν β (nextCentral hK σ n (z n))
        (nextDeviation hK n (z n) (reconstructed hK σ r (z 0) n)))
    (hθ : ∀ n < N, (θ n)^2 = 1)
    (hs : ∀ n < N, ‖reconstructed hK σ r (z 0) (n+1) (low n)‖ ≤
      θ n * (z (n+1) (low n)).2)
    (ht : ∀ n < N, ‖reconstructed hK σ r (z 0) (n+1) (low n)‖ ≤
      θ n * (nextCentral hK σ n (z n) (low n)).2) :
    ∀ n ≤ N, ∀ j, z n j = transfer hK (σ j) n (z 0 j) ∧
      ∀ p : Band (σ j) (r j),
        z n j + reconstructed hK σ r (z 0) n j p = transfer hK p n (z 0 j) := by
  have hc : ∀ n ≤ N, z n = fun j => transfer hK (σ j) n (z 0 j) := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro hn
      have hn' : n < N := hn
      have hi := ih hn'.le
      have he' := he n hn'
      rw [nextDeviation_eq hK (z n) (z 0) n hi] at he'
      have hh := central_unique ν (low n) (z (n+1)) (nextCentral hK σ n (z n))
        (reconstructed hK σ r (z 0) (n+1)) (hθ n hn') (hx n hn') (hz n hn') he'
        (sign_shifted ν (hθ n hn') (hs n hn')) (sign_shifted ν (hθ n hn') (ht n hn'))
      rw [hh,hi]
      rfl
  intro n hn j
  have h := congrFun (hc n hn) j
  refine ⟨h,?_⟩
  intro p
  change z n j + (transfer hK p n (z 0 j) - transfer hK (σ j) n (z 0 j)) = _
  rw [h]
  abel

end Kirchhoff.Weights.Cluster
