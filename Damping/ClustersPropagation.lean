module

public import Damping.ClustersFlow

@[expose] public section

/-!
# Propagation of a spectral cluster

The clock r(s) can be any nonnegative scale with total at most one.
For the application r(s) = 1/λ_{j(s)}. The Gaussian width absorbs
growth uniformly in the number of steps and in the varied path.
-/

noncomputable section
namespace Damping.Clusters

open Real Finset Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
variable {X Y U V B C D F : ℕ → ℝ → E →L[ℝ] E}
variable {k a d m : ℕ → ℝ} {n : ℕ}

/-- Endpoint operators of the arcs. -/
def ends (X : ℕ → ℝ → E →L[ℝ] E) (s : ℕ) := X s 1

theorem ends_bound
    (hX : ∀ s < n, IsFlow (B s) (X s)) (hk : ∀ s < n, 0 ≤ k s)
    (hB : ∀ s < n, ∀ t ∈ Icc (0:ℝ) 1, ‖B s t‖ ≤ k s) :
    ∀ s < n, ‖ends X s‖ ≤ exp (3 * k s) := by
  intro s hs
  exact ((hX s hs).bound (hk s hs) (hB s hs) (right_mem_Icc.mpr zero_le_one)).trans
    (exp_le_exp.mpr (by linarith [hk s hs]))

theorem ends_sub_bound
    (hX : ∀ s < n, IsFlow (B s) (X s)) (hY : ∀ s < n, IsFlow (C s) (Y s))
    (hk : ∀ s < n, 0 ≤ k s) (ha : ∀ s < n, 0 ≤ a s)
    (hB : ∀ s < n, ∀ t ∈ Icc (0:ℝ) 1, ‖B s t‖ ≤ k s)
    (hC : ∀ s < n, ∀ t ∈ Icc (0:ℝ) 1, ‖C s t‖ ≤ k s)
    (hBC : ∀ s < n, ∀ t ∈ Icc (0:ℝ) 1, ‖B s t - C s t‖ ≤ a s) :
    ∀ s < n, ‖ends X s - ends Y s‖ ≤ exp (3 * k s) * a s := by
  intro s hs
  exact ((hX s hs).sub_bound (hY s hs) (hk s hs) (ha s hs)
    (hB s hs) (hC s hs) (hBC s hs) (right_mem_Icc.mpr zero_le_one)).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [hk s hs])) (ha s hs))

/-- Sensitivity to a change of path, including variation of the starting central pair. -/
theorem flow_deviations
    (hX : ∀ s < n, IsFlow (B s) (X s)) (hY : ∀ s < n, IsFlow (C s) (Y s))
    (hU : ∀ s < n, IsFlow (D s) (U s)) (hV : ∀ s < n, IsFlow (F s) (V s))
    (hk : ∀ s < n, 0 ≤ k s) (ha : ∀ s < n, 0 ≤ a s)
    (hd : ∀ s < n, 0 ≤ d s) (hm : ∀ s < n, 0 ≤ m s)
    (hB : ∀ s < n, ∀ t ∈ Icc (0:ℝ) 1, ‖B s t‖ ≤ k s)
    (hC : ∀ s < n, ∀ t ∈ Icc (0:ℝ) 1, ‖C s t‖ ≤ k s)
    (hD : ∀ s < n, ∀ t ∈ Icc (0:ℝ) 1, ‖D s t‖ ≤ k s)
    (hF : ∀ s < n, ∀ t ∈ Icc (0:ℝ) 1, ‖F s t‖ ≤ k s)
    (hBC : ∀ s < n, ∀ t ∈ Icc (0:ℝ) 1, ‖B s t - C s t‖ ≤ a s)
    (hDF : ∀ s < n, ∀ t ∈ Icc (0:ℝ) 1, ‖D s t - F s t‖ ≤ a s)
    (hBD : ∀ s < n, ∀ t ∈ Icc (0:ℝ) 1, ‖B s t - D s t‖ ≤ d s)
    (hCF : ∀ s < n, ∀ t ∈ Icc (0:ℝ) 1, ‖C s t - F s t‖ ≤ d s)
    (hM : ∀ s < n, ∀ t ∈ Icc (0:ℝ) 1, ‖B s t - C s t - (D s t - F s t)‖ ≤ m s)
    (z z' : E) :
    ‖deviation (ends X) (ends Y) n z - deviation (ends U) (ends V) n z'‖ ≤
      exp (3*∑ s ∈ range n, k s) *
        ((∑ s ∈ range n, a s) * ‖z - z'‖ +
          ((∑ s ∈ range n, m s) + 2 * (∑ s ∈ range n, a s) *
            ∑ s ∈ range n, d s) * ‖z'‖) := by
  rw [Finset.mul_sum]
  refine deviation_sub (k := fun s => 3*k s) (a := a) (d := d) (m := m)
    (ends_bound hX hk hB) (ends_bound hY hk hC)
    (ends_bound hU hk hD) (ends_bound hV hk hF) ha hd
    (ends_sub_bound hX hY hk ha hB hC hBC)
    (ends_sub_bound hU hV hk ha hD hF hDF)
    (ends_sub_bound hX hU hk hd hB hD hBD)
    (ends_sub_bound hY hV hk hd hC hF hCF) ?_ z z'
  intro s hs
  exact (hX s hs).mixed_bound (hY s hs) (hU s hs) (hV s hs)
    (hk s hs) (ha s hs) (hd s hs) (hm s hs) (hB s hs) (hC s hs)
    (hD s hs) (hF s hs) (hBC s hs) (hDF s hs) (hBD s hs) (hCF s hs)
    (hM s hs) (right_mem_Icc.mpr zero_le_one)

end Damping.Clusters
