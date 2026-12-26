module

public import Kirchhoff.Gevrey.MeanTransfer
public import Kirchhoff.Gevrey.FarSum
public import Kirchhoff.Cascade.FarTransfer

@[expose] public section

/-!
# Averaging along independent trial arcs of the finite Kirchhoff dynamics

The propagated pair can differ from the pair determining the coefficient.
The only compatibility required at joins is the recurrence for this propagated
pair, with the same transfer that enters the band construction.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MeanTransfer

open Real Set Finset Averaging Cascade

variable {ι : Type*} [Fintype ι]

def segment (u : Far.Arc ι) (b : ℝ) : Segment := ⟨u.coeffAt b, u.T⟩

def scalar (u : Far.Arc ι) (b : ℝ) (i : ι) (z : Gluing.Pair) : Arc :=
  ⟨u.ρ i, u.T, u.coeffAt b, (u.motion b i z).x, (u.motion b i z).v⟩

@[simp] theorem scalar_mean (u : Far.Arc ι) (b : ℝ) (i : ι) (z : Gluing.Pair) :
    (scalar u b i z).mean = (segment u b).mean := rfl

def pairSq (z : Gluing.Pair) := sizeSq z.1 z.2

@[simp] theorem scalar_zero (u : Far.Arc ι) (b : ℝ) (i : ι) (z : Gluing.Pair) :
    (scalar u b i z).S 0 = pairSq z := by
  change pairSq ((u.motion b i z).x 0, (u.motion b i z).v 0) = _
  rw [u.motion_zero]

@[simp] theorem scalar_stop (u : Far.Arc ι) (b : ℝ) (i : ι) (z : Gluing.Pair) :
    (scalar u b i z).S u.T = pairSq (u.action b i z) := by
  change pairSq ((u.motion b i z).x u.T, (u.motion b i z).v u.T) = _
  rw [u.motion_end]

variable {μ β E L D b M : ℝ} {u : Far.Arc ι}

/-- All scalar hypotheses follow from the short-arc bootstrap of the source
construction and the duration bound. They are independent of the vector z. -/
theorem scalar_valid (h : Far.Arc.Valid μ β E L D b u) (hμ : 0 < μ)
    (hm : Far.Arc.control μ β E L ≤ M) (hd : D ≤ M) (i : ι) (z : Gluing.Pair) :
    Arc.Valid M (scalar u b i z) := by
  have hv := h.controlled hμ i z
  have hone := hv.start.one.trans hm
  refine ⟨hone, hv.freq_pos.le, h.duration, h.upper.trans hd, ?_, ?_, hv.dx, hv.dv⟩
  · exact continuous_iff_continuousAt.mpr fun t =>
      (ShortArcs.hasDerivAt_coeff b u.ρ u.z t).continuousAt
  · intro t ht
    have hh := hv.bound t ht
    have hi := (inv_le_inv₀ (zero_lt_one.trans_le hone) (inv_pos.mpr hh.pos)).mpr
      (hh.inverse.trans hm)
    rw [inv_inv] at hi
    exact ⟨hi, hh.upper.trans hm⟩

/-- The true passive action on one return, in the energy of its own
coefficient mean. Its logarithmic loss is quadratic in the physical
frequency in generation units. -/
theorem averaged_action (h : Far.Arc.Valid μ β E L D b u) (hμ : 0 < μ)
    (hm : Far.Arc.control μ β E L ≤ M) (hd : D ≤ M)
    (i : ι) (z : Gluing.Pair) (hs : 4 * M^3 * u.ρ i ≤ 1) :
    Distortion (4 * M^4 * (u.ρ i)^2 * u.T)
      (energy (segment u b).mean z.1 z.2)
      (energy (segment u b).mean (u.action b i z).1 (u.action b i z).2) := by
  have hh := (scalar_valid h hμ hm hd i z).averaged_mean hs
  let Q := fun p : Gluing.Pair => energy (segment u b).mean p.1 p.2
  change Distortion (4 * M^4 * (u.ρ i)^2 * u.T)
    (Q ((u.motion b i z).x 0, (u.motion b i z).v 0))
    (Q ((u.motion b i z).x u.T, (u.motion b i z).v u.T)) at hh
  rw [u.motion_zero, u.motion_end] at hh
  exact hh

/-- Endpoint conversion occurs only once, however many generations intervene. -/
theorem pair_estimate {z v : Gluing.Pair} {r : ℝ} (h : Distortion r (pairSq z) (pairSq v)) :
    ‖v‖ ≤ 2 * Real.exp (r/2) * ‖z‖ ∧ ‖z‖ ≤ 2 * Real.exp (r/2) * ‖v‖ := by
  have hd := h.sqrt (sizeSq_nonneg _ _) (sizeSq_nonneg _ _)
  have h₁ (x : Gluing.Pair) : ‖x‖ ≤ √(pairSq x) := Far.Arc.norm_le _
  have h₂ (x : Gluing.Pair) : √(pairSq x) ≤ 2 * ‖x‖ := by
    change √(Far.sizeSq x.1 x.2) ≤ _
    rw [Far.Arc.pair_size]
    exact Directions.asPair_symm_bound _
  constructor
  · apply (h₁ v).trans
    apply hd.forward.trans
    apply (mul_le_mul_of_nonneg_left (h₂ z) (Real.exp_pos _).le).trans
    exact le_of_eq (by ring)
  · apply (h₁ z).trans
    apply hd.backward.trans
    apply (mul_le_mul_of_nonneg_left (h₂ v) (Real.exp_pos _).le).trans
    exact le_of_eq (by ring)

def along (U : ℕ → Far.Arc ι) (b : ℝ) (i : ι) (y : ℕ → Gluing.Pair) (first k : ℕ) : Arc :=
  scalar (U (first+k)) b i (y (first+k))

variable {U : ℕ → Far.Arc ι} {i : ι} {y : ℕ → Gluing.Pair} {first n : ℕ}

theorem along_chain (hμ : 0 < μ) (hm : Far.Arc.control μ β E L ≤ M) (hd : D ≤ M)
    (hv : ∀ k ≤ n, Far.Arc.Valid μ β E L D b (U (first+k)))
    (hy : ∀ k ≤ n, y (first+k+1) = (U (first+k)).action b i (y (first+k))) :
    Chain M (along U b i y first) n := by
  refine ⟨fun k hk => scalar_valid (hv k hk) hμ hm hd i _, ?_⟩
  intro k hk
  exact Far.along_join (hy k hk.le)

@[simp] theorem along_start (U : ℕ → Far.Arc ι) (b : ℝ) (i : ι)
    (y : ℕ → Gluing.Pair) (first : ℕ) :
    (along U b i y first 0).S 0 = pairSq (y first) := scalar_zero ..

theorem along_finish (hy : y (first+n+1) = (U (first+n)).action b i (y (first+n))) :
    (along U b i y first n).S (along U b i y first n).T = pairSq (y (first+n+1)) := by
  rw [hy]
  exact scalar_stop ..

theorem along_generation {p : Parameters} {g : Guide} {r : Layout} {ρ H : ℝ}
    (hμ : 0 < μ) (hm : Far.Arc.control μ β E L ≤ p.M) (hd : D ≤ p.M)
    (hv : ∀ k ≤ n, Far.Arc.Valid μ β E L D b (U (first+k)))
    (hy : ∀ k ≤ n, y (first+k+1) = (U (first+k)).action b i (y (first+k)))
    (hr : r.Valid p.pieces n)
    (ht : Follows p r g (fun k => segment (U (first+k)) b) n)
    (hf : ∀ k ≤ n, (U (first+k)).ρ i ≤ ρ) (hc : ↑(n+1) ≤ H) :
    Distortion ((2 * p.M^2 + 2*p.M + p.M * p.variationCost) * min 1 (ρ * H) +
      8 * p.M^5 * ρ^2 * H) (pairSq (y first)) (pairSq (y (first+n+1))) := by
  have hchain := along_chain hμ hm hd hv hy
  have hh := Follows.generation (U := along U b i y first) ht hr hchain hf hc
  rw [along_start, along_finish (hy n le_rfl)] at hh
  exact hh


/-- Group the true trial actions by generation. The threshold for each
constant is chosen before the mode space, the path, and the trial data.
Only the coefficient and duration comparisons enter the guide assumptions. -/
theorem profile_path {a : ℝ} {X : Shift} {W F δ : ℝ} (ha : 1 < a) (hX : 0 < X.x)
    (M : ℝ) (hW : 0 ≤ W) (hf : 1 ≤ F) (hδ : 0 < δ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ p : Parameters, p.M = M →
      ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∀ J ≥ J₀,
      ∀ {ι : Type} [Fintype ι] {μ β E L D b : ℝ} {l j₀ N : ℕ}
        {U : ℕ → Far.Arc ι} {i : ι} {y : ℕ → Gluing.Pair}
        {first n : ℕ → ℕ} {r : ℕ → Layout} {g : ℕ → Guide},
        0 < μ → Far.Arc.control μ β E L ≤ p.M → D ≤ p.M →
        l + K ≤ j₀ →
        (∀ j < N, first (j+1) = first j + n j + 1) →
        (∀ j ≤ N, ∀ k ≤ n j, Far.Arc.Valid μ β E L D b (U (first j + k))) →
        (∀ j ≤ N, ∀ k ≤ n j, y (first j + k + 1) =
          (U (first j + k)).action b i (y (first j + k))) →
        (∀ j ≤ N, (r j).Valid p.pieces (n j)) →
        (∀ j ≤ N, Follows p (r j) (g j) (fun k => segment (U (first j + k)) b) (n j)) →
        (∀ j ≤ N, ∀ k ≤ n j, (U (first j + k)).ρ i ≤ FarSum.freq a W l (j₀ + j)) →
        (∀ j ≤ N, ↑(n j + 1) ≤ F * FarSum.ceilClock a J (FarSum.profile X) (j₀ + j)) →
        Distortion (δ * FarSum.ceilClock a J (FarSum.profile X) l)
          (pairSq (y (first 0))) (pairSq (y (first N + n N + 1))) := by
  obtain ⟨K₀, hk⟩ := FarSum.profile_product ha hX M hW hf hδ
  refine ⟨K₀, ?_⟩
  intro K hK p hp
  subst M
  obtain ⟨J₀, hj, E₀, he, hb⟩ := hk K hK p.variationCost p.variationCost_nonneg 0 le_rfl
  refine ⟨J₀, hj, ?_⟩
  intro J hJ ι inst μ β E L D b l j₀ N U i y first n r g
    hμ hm hd hfar hlink hv hy hr hg hfreq hcount
  let A := fun j => along U b i y (first j)
  let B := fun j k => (A j k).mean
  have hchain : ∀ j ≤ N, Chain p.M (A j) (n j) :=
    fun j hj' => along_chain hμ hm hd (hv j hj') (hy j hj')
  have hjoin : ∀ j < N, (A j (n j)).S (A j (n j)).T = (A (j+1) 0).S 0 := by
    intro j hj'
    unfold A
    rw [along_finish (hy j hj'.le _ le_rfl), along_start, hlink _ hj']
  have had : ∀ j ≤ N, ∀ k ≤ n j, Admissible p.M (B j k) :=
    fun j hj' k hk' => ((hchain j hj').valid k hk').mean_bounds
  have hvar : ∀ j ≤ N, variation (B j) (n j) ≤ p.variationCost :=
    fun j hj' => (hg j hj').mean_variation (hr j hj')
      (fun k hk' => observe_bounded ((hchain j hj').valid k hk'))
  have hmis : ∀ j ≤ N, mismatch (A j) (B j) (n j) ≤
      0 + F * FarSum.ceilClock a J (FarSum.profile X) (j₀+j) * 0 := by
    intro j _
    simp [mismatch, B]
  have he' : (∑ _j ∈ range (N+1), (0 : ℝ)) ≤ E₀ := by simpa using he.le
  have hu := hb J hJ (η := fun _ => 0) hfar hchain hjoin had hfreq hcount hvar hmis
    (fun _ _ => le_rfl) he'
  unfold A at hu
  rw [along_start, along_finish (hy N le_rfl _ le_rfl)] at hu
  exact hu

end Kirchhoff.Gevrey.MeanTransfer

#print axioms Kirchhoff.Gevrey.MeanTransfer.averaged_action
#print axioms Kirchhoff.Gevrey.MeanTransfer.pair_estimate
#print axioms Kirchhoff.Gevrey.MeanTransfer.along_generation
#print axioms Kirchhoff.Gevrey.MeanTransfer.profile_path
