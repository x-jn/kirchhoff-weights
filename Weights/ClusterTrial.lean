module

public import Weights.ClusterMotion
public import Weights.ClusterCompare

@[expose] public section

/-!
# Uniform separation at an unmatched section

The packet reserve is computed with the trial energy before stopping
the orbit. A fixed amount of the flat reserve pays for all the
corrections in the tube. The remainder bounds the signed distance
of the restored velocity from the double root.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Weights.Cluster

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
  {D : support M → Param} {r : support M → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  (a : c.PacketSystem D r ν) {H B C δ : ℝ} {L : ℕ → support M → ℝ}
  {z : c.Path} {κ : ℕ → Packets D r → ℝ} {i : ℕ}

theorem tube_margin
    (m : (c.packetPath z κ).Window (ν := ν) (β := a.β) (T := a.T)
      (ρ := a.ρ) (c.marked a.start) c.N H L)
    (hi : i < c.N)
    (hr : δ^2 + energyFactor a.β H * (∑ j, tolerance (r j)) ≤ c.margin a.β z i)
    {g : Packets D r} (hg : g ∈ Candidate.Tube D r) :
    let l := c.marked a.start i
    δ ^ 2 ≤ c.energyAt z i -
      energy ν a.β (replaceV l ((c.packetPath z κ).base i) 0) g + (meanV ν l g)^2 := by
  have he := c.packet_reserve ν a.start a.β z κ hi.le
  have hh : c.energyAt z i ≤ H := m.energy i hi
  have hm : 0 ≤ c.margin a.β z i :=
    (add_nonneg (sq_nonneg δ) (mul_nonneg (energyFactor_nonneg _ _)
      (Finset.sum_nonneg fun _ _ => (tolerance_pos _).le))).trans hr
  have h0 := he.trans_le ((sub_le_self _ hm).trans hh)
  have hf : ∀ j, ‖g j‖ ≤ tolerance (r j) := hg
  have hc := (m.profile i hi).tube_energy h0 (m.unit i hi) hf (by
    rw [initialBudget_replaceV _ (m.active i hi)]
    exact m.small i hi)
  dsimp only
  linarith only [he,(abs_le.mp hc).2,hr,sq_nonneg (meanV ν (c.marked a.start i) g)]

theorem signed_energy
    (m : (c.packetPath z κ).Window (ν := ν) (β := a.β) (T := a.T)
      (ρ := a.ρ) (c.marked a.start) c.N H L)
    (hi : i < c.N) (hθ : |a.θ i| = 1)
    (hr : δ^2 + energyFactor a.β H * (∑ j, tolerance (r j)) ≤ c.margin a.β z i)
    {g : Packets D r} (hg : g ∈ Candidate.Tube D r) :
    let l := c.marked a.start i
    let y := restored ν l (a.θ i) a.β (c.energyAt z i) ((c.packetPath z κ).base i) g
    energy ν a.β y g = c.energyAt z i ∧ δ ≤ a.θ i * ((y l).2 + meanV ν l g) := by
  have hθ' : (a.θ i)^2 = 1 := by rw [← sq_abs,hθ,one_pow]
  have hm := a.tube_margin m hi hr hg
  refine ⟨sectionVelocity_energy ν _ _ _ hθ' ((sq_nonneg δ).trans hm),?_⟩
  simp only [restored,replaceV,ite_true,sectionVelocity,lowRoot_shift hθ']
  exact (le_abs_self δ).trans ((Real.sqrt_sq_eq_abs δ).symm.trans_le (Real.sqrt_le_sqrt hm))

variable {a} {X : Type*} [TopologicalSpace X] {z₀ : X → c.Path}
  {stop : X → ℕ → Packets D r → ℝ}

namespace Trials

variable (q : a.Trials z₀ stop L H B C)
include q

theorem section_energy (x : X) (hi : i < c.N) :
    let y := c.packetPath (z₀ x) (stop x)
    energy ν a.β (y.state a.elastic a.damping a.time (c.marked a.start) a.θ i)
      (y.errors a.elastic a.damping a.time (c.marked a.start) a.θ i) = c.energyAt (z₀ x) i :=
  (a.signed_energy (q.window x) hi (q.sign i hi.le) (δ := 0)
    (by simpa using q.reserve x i hi) (q.inside x i hi.le)).1

theorem orientation (x : X) (hi : i < c.N)
    (hr : δ^2 + energyFactor a.β H * (∑ j, tolerance (r j)) ≤ c.margin a.β (z₀ x) i) :
    let y := c.packetPath (z₀ x) (stop x)
    let l := c.marked a.start i
    δ ≤ a.θ i * (((y.state a.elastic a.damping a.time (c.marked a.start) a.θ i) l).2 +
      meanV ν l (y.errors a.elastic a.damping a.time (c.marked a.start) a.θ i)) :=
  (a.signed_energy (q.window x) hi (q.sign i hi.le) hr (q.inside x i hi.le)).2

theorem small (x : X) (hi : i < c.N) :
    Damping.Arcs.boost H a.T * (Damping.Arcs.ceiling H *
      (4 * initialBudget (L i) (fun j => tolerance (r j))
        ((c.packetPath (z₀ x) (stop x)).state a.elastic a.damping a.time
          (c.marked a.start) a.θ i))) ≤ 1 := by
  rw [Candidate.state,restored,initialBudget_replaceV _ ((q.window x).active i hi)]
  exact (q.window x).small i hi

end Trials

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
