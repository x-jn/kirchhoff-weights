module

public import Weights.ClusterTrialCompare
public import Weights.ClusterExternal
public import Weights.ClusterTrace
public import Unified.BootstrapRoles

@[expose] public section

/-!
# Source parameters of the actual packet trajectory

The active central coordinates are removed from the full strain and
kinetic energy. Deviations contribute on both sides of every switch.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open MeasureTheory Set Cascade Weights.Cluster Finset

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}

def packetActive (e : Fin M) : Finset (support M) :=
  univ.filter fun j => j.val ∈ activeAt e.val

@[simp] theorem mem_packetActive {e : Fin M} {j : support M} :
    j ∈ packetActive e ↔ j.val ∈ activeAt e.val := by
  simp [packetActive]

namespace PacketSystem

variable {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    (g : c.PacketSystem D r ν) (z : c.Path) (κ : ℕ → Packets D r → ℝ)

def sourceParams : Bootstrap.Parameters c.m (ℝ × ℝ) :=
  fun e i => Weights.Cluster.parameters ν (packetActive e) g.β (g.point z κ (c.stamp e i))
    (g.error z κ (c.stamp e i))

theorem sourceParams_eq (e : Fin M) (i : c.Time e) :
    g.sourceParams z κ e i =
      reading ν (packetActive e) g.β (g.arc z κ (c.stamp e i) 0) := by
  have hx : central (g.arc z κ (c.stamp e i) 0) = g.point z κ (c.stamp e i) :=
    (c.packetPath z κ).central_initial g.elastic g.damping g.time (c.marked g.start) g.θ _
  have ha : g.arc z κ (c.stamp e i) 0 =
      assemble (g.point z κ (c.stamp e i)) (g.error z κ (c.stamp e i)) :=
    (c.packetPath z κ).trajectory_initial g.elastic g.damping g.time (c.marked g.start) g.θ _
  have hf : (g.sourceParams z κ e i).1 =
      (reading ν (packetActive e) g.β (g.arc z κ (c.stamp e i) 0)).1 := by
    rw [reading_fst,hx,ha]
    exact eq_sub_of_add_eq (parameters_coefficient ν _ _ _ _)
  refine Prod.ext hf ?_
  rw [reading_snd,hx,← hf]
  exact parameters_energy ν _ _ _ _

theorem point_other (s : ℕ) (j : support M) (hj : j ≠ c.marked g.start s) :
    g.point z κ s j = c.read s j.val z := by
  simp only [point,Candidate.state,restored,replaceV,ite_eq_right hj,packetPath]

theorem point_active (hz : c.Matches z) (e : Fin M) (i : c.Time e) (j : c.Axis e)
    (hj : c.label e i j ∈ support M) :
    g.point z κ (c.stamp e i) ⟨c.label e i j,hj⟩ = z.1 e i j := by
  rw [g.point_other z κ]
  · exact c.read_active hz e i j
  intro h
  exact c.label_ne_low e i j ((congrArg Subtype.val h).trans
    (c.marked_val g.start (c.stamp_le e i)))

end PacketSystem
end Kirchhoff.Unified.Stage.Restore.Clock
