module

public import Weights.ClusterPath
public import Weights.ClusterBoundary

@[expose] public section

/-!
# Reconstruction at a matched central path

The finite-dimensional compatibility conditions can be read directly
on a candidate. They refer to the central coordinates and one real
energy at each node. The conclusion includes the equality of the
entire endpoint packet with the initial packet on the next flight.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β T : ℝ} {ρ : ℕ → ℝ}

theorem restored_margin (low : ι) {θ E : ℝ} (z : ι → Pair) (h : Packets σ r)
    (hθ : θ^2 = 1)
    (hd : (2 * ‖h low‖)^2 ≤ E - energy ν β (replaceV low z 0) h + (meanV ν low h)^2) :
    ‖h low‖ ≤ θ * (restored ν low θ β E z h low).2 := by
  have ht := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq (by positivity : 0 ≤ 2 * ‖h low‖)] at ht
  have hθ' : |θ| = 1 := by rw [← Real.sqrt_sq_eq_abs,hθ,Real.sqrt_one]
  have hm : |θ * meanV ν low h| ≤ ‖h low‖ := by
    rw [abs_mul,hθ',one_mul]
    exact meanV_bound ν low h
  have hs := lowRoot_shift hθ E (meanV ν low h) (energy ν β (replaceV low z 0) h)
  simp only [restored,replaceV,ite_true,sectionVelocity]
  linarith [(abs_le.mp hm).2]

namespace Candidate

variable (hβ : 0 ≤ β) (hp : ∀ i, dissipative ν (phase σ r (ρ i))) (hT : 0 ≤ T)
  (low : ℕ → ι) (θ : ℕ → ℝ) (w : Candidate σ r) {N : ℕ}

def arrival (i : ℕ) : Packets σ r :=
  w.trajectory hβ hp hT low θ i (w.duration hβ hp hT low θ i)

def spent (i : ℕ) : ℝ :=
  loss ν (phase σ r (ρ i)) (w.trajectory hβ hp hT low θ i) 0 (w.duration hβ hp hT low θ i)

def margin (i : ℕ) : Prop :=
  (2 * ‖w.errors hβ hp hT low θ i (low i)‖)^2 ≤
    w.value i - energy ν β (replaceV (low i) (w.base i) 0) (w.errors hβ hp hT low θ i) +
      (meanV ν (low i) (w.errors hβ hp hT low θ i))^2

theorem realizes
    (hd : ∀ i < N, 0 < w.duration hβ hp hT low θ i)
    (hθ : ∀ i ≤ N, (θ i)^2 = 1)
    (hm : ∀ i ≤ N, w.margin hβ hp hT low θ i)
    (hx : ∀ i < N, (w.base (i+1) (low (i+1))).1 =
      (central (w.arrival hβ hp hT low θ i) (low (i+1))).1)
    (hz : ∀ i < N, ∀ j, j ≠ low (i+1) →
      w.base (i+1) j = central (w.arrival hβ hp hT low θ i) j)
    (he : ∀ i < N, w.value (i+1) + w.spent hβ hp hT low θ i = w.value i)
    (ht : ∀ i < N, ‖w.errors hβ hp hT low θ (i+1) (low (i+1))‖ ≤
      θ (i+1) * (central (w.arrival hβ hp hT low θ i) (low (i+1))).2) :
    (∀ i ≤ N, ∀ j, w.state hβ hp hT low θ i j =
      transfer (w.regular hβ hp hT low θ) (σ j) i (w.seed ν β low θ j)) ∧
    (∀ i < N, w.arrival hβ hp hT low θ i = w.trajectory hβ hp hT low θ (i+1) 0) := by
  let Z := w.trajectory hβ hp hT low θ
  let z := w.state hβ hp hT low θ
  let D := w.duration hβ hp hT low θ
  have h0 (i : ℕ) : Z i 0 = assemble (z i)
      (reconstructed (w.regular hβ hp hT low θ) σ r (z 0) i) := by
    exact (w.trajectory_initial hβ hp hT low θ i).trans
      (congrArg (assemble (z i)) (w.errors_eq hβ hp hT low θ i))
  have hv (i : ℕ) (hi : i ≤ N) : energy ν β (z i)
      (reconstructed (w.regular hβ hp hT low θ) σ r (z 0) i) = w.value i := by
    rw [← energy_assemble,← h0]
    exact w.trajectory_energy hβ hp hT low θ i (hθ i hi)
      ((sq_nonneg _).trans (hm i hi))
  have hX (i) (hi : i < N) : (z (i+1) (low (i+1))).1 =
      (central (Z i (D i)) (low (i+1))).1 := hx i hi
  have hP (i) (hi : i < N) (j) (hj : j ≠ low (i+1)) :
      z (i+1) j = central (Z i (D i)) j := by
    have hp' : z (i+1) j = w.base (i+1) j := by
      simp [z,state,restored,replaceV,hj]
    exact hp'.trans (hz i hi j hj)
  have ho := packet_matching (N := N) (ν := ν) (β := β) (w.regular hβ hp hT low θ)
    hd z Z (fun i => low (i+1)) (fun i => θ (i+1))
    (fun i _ => (w.trajectory_solves hβ hp hT low θ i).mono
      (Icc_subset_Icc_right (w.duration_mem hβ hp hT low θ i).2))
    (fun _ _ _ _ => rfl) (fun i _ => h0 i) hX hP
    (fun i hi => by rw [hv (i+1) hi,hv i hi.le]; exact he i hi)
    (fun i hi => hθ (i+1) hi)
    (fun i hi => by
      unfold z
      rw [← errors_eq]
      exact restored_margin (low (i+1)) (w.base (i+1)) _ (hθ (i+1) hi) (hm (i+1) hi))
    (fun i hi => by unfold z; rw [← errors_eq]; exact ht i hi)
  constructor
  · intro i hi j
    rw [← w.state_zero hβ hp hT low θ]
    exact ho.1 i hi j
  exact fun i hi => (ho.2.1 i hi).trans (h0 (i+1)).symm

theorem continuous_arrival_spent {X : Type*} [TopologicalSpace X] {u : X → Candidate σ r}
    (R : ℕ → Set (X × Packets σ r))
    (hbase : ∀ i ≤ N, Continuous (fun x => (u x).base i))
    (hvalue : ∀ i ≤ N, Continuous (fun x => (u x).value i))
    (hclock : ∀ i < N, ContinuousOn (fun p : X × Packets σ r => (u p.1).clock i p.2) (R i))
    (hR : ∀ i < N, ∀ x, (x, (u x).errors hβ hp hT low θ i) ∈ R i)
    (i : ℕ) (hi : i < N) :
    Continuous (fun x => (u x).duration hβ hp hT low θ i) ∧
    Continuous (fun x => (u x).arrival hβ hp hT low θ i) ∧
    Continuous (fun x => (u x).spent hβ hp hT low θ i) := by
  have hh := (continuous_errors hβ hp hT low θ R hbase hvalue hclock hR).2 i hi.le
  have hz := continuous_sectionInput ν (low i) (θ i) β (hvalue i hi.le) (hbase i hi.le) hh
  have hd : Continuous (fun x => (u x).duration hβ hp hT low θ i) := (continuous_clip T).comp
    ((hclock i hi).comp_continuous (continuous_id.prodMk hh) (hR i hi))
  have hd' := fun x => (u x).duration_mem hβ hp hT low θ i
  exact ⟨hd,flow_continuous hβ (hp i) hT hz hd hd',
    flow_loss_continuous hβ (hp i) hT hz hd hd'⟩

end Candidate

end Kirchhoff.Weights.Cluster
