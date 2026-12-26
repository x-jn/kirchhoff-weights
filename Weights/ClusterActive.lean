module

public import Weights.ClusterCompare
public import Weights.ClusterPassive
public import Damping.ArcsActive

@[expose] public section

/-!
# The central active system of a packet arc

Its coefficient is the true spectral average. The scalar equations
hold at the marked parameters. Their common energy control and the
size of their initial pairs follow from the averaged equations and
the prescribed tube, even when the marks are not atoms.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open MeasureTheory Set Finset
open Damping.Arcs (Active Control boost ceiling_ge)

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β H T : ℝ} {p : Packets σ r} {Z : ℝ → Packets σ r} {L : ι → ℝ}
  {z : ι → Pair} {f : Packets σ r} {A : Finset ι}

theorem tolerance_le_one (r : ℝ) : tolerance r ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    zero_le_two)

theorem Profile.initial_marked (b : Profile ν β H T (excess L) p)
    (hH : 2 ≤ H) (hL : ∀ j, 1 ≤ L j)
    (he : energy ν β z f ≤ H) (hf : f ∈ Candidate.Tube σ r)
    (hb : boost H T * (Damping.Arcs.ceiling H *
      (4 * initialBudget L (fun j => tolerance (r j)) z)) ≤ 1)
    (j : ι) : ‖central (assemble z f) j‖ ≤ Damping.Arcs.ceiling H := by
  have hu := initialBudget_le_one b.one b.time hL hb
  have hv := b.initial_central he (κ := fun j => tolerance (r j)) hf
  have hs := (single_le_sum (f := fun i => L i ^ 2 * ‖z i‖ ^ 2)
    (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ j)).trans hv
  have hl : 1 ≤ L j ^ 2 := one_le_pow₀ (hL j)
  have hn := (le_mul_of_one_le_left (sq_nonneg ‖z j‖) hl).trans hs
  have hp : ‖z j‖ ≤ 2 * H := by nlinarith only [hn,hu,hH]
  have hq : ‖f j (centre σ r j)‖ ≤ 1 :=
    ((f j).norm_coe_le_norm _).trans ((hf j).trans (tolerance_le_one _))
  rw [central,assemble_apply]
  refine (norm_add_le _ _).trans ((add_le_add hp hq).trans ?_)
  exact le_trans (by nlinarith only [hH] : 2*H+1 ≤ H+H*H) (Damping.Arcs.ceiling_upper b.one)

def position (Z : ℝ → Packets σ r) (j : ι) (u : ℝ) := (central (Z u) j).1
def velocity (Z : ℝ → Packets σ r) (j : ι) (u : ℝ) := (central (Z u) j).2
def rate (p : Packets σ r) (j : ι) := (central p j).1
def drag (p : Packets σ r) (j : ι) := (central p j).2 / 2

theorem OnArc.active (h : OnArc ν β p Z (Icc 0 T))
    (b : Profile ν β H T (excess L) p)
    (hH : 2 ≤ H) (hL : ∀ j, 1 ≤ L j)
    (hz : Z 0 = assemble z f)
    (he : energy ν β z f ≤ H) (hf : f ∈ Candidate.Tube σ r)
    (hb : boost H T * (Damping.Arcs.ceiling H *
      (4 * initialBudget L (fun j => tolerance (r j)) z)) ≤ 1)
    (hA : A.card ≤ 3) (hρ : ∀ j ∈ A, |rate p j| ≤ H)
    (hd : ∀ j ∈ A, drag p j ∈ Icc 0 H) :
    Active A (Damping.Arcs.ceiling H) T (rate p) (drag p) (rigidity ν β Z)
      (position Z) (velocity Z) := by
  have h1 := ceiling_ge b.pos.le
  have hc := b.control h (by rwa [hz,energy_assemble])
    (by rw [hz]; exact b.initial_load he hf hL hb)
  refine ⟨⟨hc,fun j hj => (hd j hj).1,fun j _ => h.damped j (centre σ r j)⟩,
    hA,fun j hj => (hρ j hj).trans h1,fun j hj => (hd j hj).2.trans h1,?_⟩
  intro j _
  change ‖central (Z 0) j‖ ≤ _
  rw [hz]
  exact b.initial_marked hH hL he hf hb j

end Kirchhoff.Weights.Cluster
