module

public import Damping.SpectralPrefix
public import Damping.ArcsFinite
public import Weights.ClusterExistence
public import Weights.ClusterSignal

@[expose] public section

/-!
# Extending eigenmode trajectories to genuine packet trajectories

An eigenvector gives a point mass at the marked frequency. Every
off-centre parameter still obeys the oscillator, although its response
does not enter the coefficient. Uniqueness of the finite scalar system
identifies the trajectory at each mark.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase.Atomic

open Cluster Damping.Clusters.Narrow MeasureTheory Set
open Damping.Arcs (IsArc mass mass_restrict stiffness)
variable {ι : Type*} {I : Finset ι} {β T : ℝ} {γ : ℝ → ℝ} {c r : ι → ℝ}
  {ν : ∀ i : I, Measure (Band (spectralParam β γ (c i.val)) (r i.val))}
  [∀ i, IsProbabilityMeasure (ν i)]
  {W : ℝ → partialCurves β γ c r I} {X V : ι → ℝ → ℝ}

def PointLaw (ν : ∀ i : I, Measure (Band (spectralParam β γ (c i.val)) (r i.val))) : Prop :=
  ∀ i, ∀ᵐ q ∂ν i, q = origin β γ c r i.val

theorem PointLaw.moments (h : PointLaw (I := I) (β := β) (γ := γ) (c := c) (r := r) ν)
    (g : partialCurves β γ c r I) :
    strain ν 0 g = ∑ i : I, (g i (origin β γ c r i.val)).1 ^ 2 ∧
    kinetic ν 0 g = ∑ i : I, (g i (origin β γ c r i.val)).2 ^ 2 := by
  have hs (i : I) (f : Band (spectralParam β γ (c i.val)) (r i.val) → ℝ) :
      (∫ q, f q ∂ν i) = f (origin β γ c r i.val) := by
    calc
      _ = ∫ _q, f (origin β γ c r i.val) ∂ν i := integral_congr_ae
        ((h i).mono fun _ he => congrArg f he)
      _ = _ := by simp
  rw [strain_integral,kinetic_integral]
  simp only [Pi.zero_apply,Prod.fst_zero,Prod.snd_zero,zero_add,hs,and_self]

theorem PointLaw.read_energy
    (h : PointLaw (I := I) (β := β) (γ := γ) (c := c) (r := r) ν)
    {t : ℝ} (hr : ∀ i : I, W t i (origin β γ c r i.val) = (X i.val t,V i.val t)) :
    energy ν β 0 (W t) = Damping.Arcs.energy I β X V t := by
  rw [energy,Damping.Arcs.energy,(h.moments (W t)).1,(h.moments (W t)).2]
  simp only [hr]
  rw [← mass_restrict I X,← mass_restrict I V]
  unfold potential Damping.Arcs.potential mass
  ring

theorem PointLaw.central_solution
    (h : PointLaw (I := I) (β := β) (γ := γ) (c := c) (r := r) ν)
    (hw : OnArc ν β (phase (centres β γ c I) (fun i => r i.val) 1) W (Icc 0 T)) :
    IsArc Finset.univ β (fun i : I => c i.val) (fun i => Real.sqrt β * γ (c i.val))
      (fun i t => (W t i (origin β γ c r i.val)).1)
      (fun i t => (W t i (origin β γ c r i.val)).2) (Icc 0 T) := by
  intro t ht i _
  have hu := hw.damped i (origin β γ c r i.val) t ht
  have hc : rigidity ν β W t = stiffness Finset.univ β
      (fun i : I => fun t => (W t i (origin β γ c r i.val)).1) t :=
    congrArg (β + ·) (h.moments (W t)).1
  change HasDerivWithinAt _ (c i.val * 1 * _) _ _ ∧
    HasDerivWithinAt _ (-(c i.val * 1) * rigidity ν β W t * _ -
      2 * (2 * Real.sqrt β * γ (c i.val) * 1 / 2) * _) _ _ at hu
  rw [mul_one,mul_one,show 2 * Real.sqrt β * γ (c i.val) / 2 =
    Real.sqrt β * γ (c i.val) by ring,hc] at hu
  exact hu

theorem PointLaw.lift
    (h : PointLaw (I := I) (β := β) (γ := γ) (c := c) (r := r) ν)
    (hβ : 0 < β) (hT : 0 ≤ T) (hd : ∀ i ∈ I, 0 ≤ Real.sqrt β * γ (c i))
    (hx : IsArc I β c (fun i => Real.sqrt β * γ (c i)) X V (Icc 0 T)) :
    ∃ W : ℝ → partialCurves β γ c r I,
      OnArc ν β (phase (centres β γ c I) (fun i => r i.val) 1) W (Icc 0 T) ∧
      (∀ i q, W 0 i q = (X i.val 0,V i.val 0)) ∧
      ∀ t ∈ Icc 0 T, ∀ i : I, W t i (origin β γ c r i.val) = (X i.val t,V i.val t) := by
  have hp : dissipative ν (phase (centres β γ c I) (fun i => r i.val) 1) := by
    apply phase_dissipative _ zero_le_one
    intro i
    filter_upwards [h i] with q hq
    rw [hq]
    change 0 ≤ 2 * Real.sqrt β * γ (c i.val)
    rw [mul_assoc]
    exact mul_nonneg zero_le_two (hd _ i.property)
  obtain ⟨W,hW,hA⟩ := exists_arc hβ.le hp
    (fun i : I => ContinuousMap.const _ (X i.val 0,V i.val 0)) hT
  have hz (i : I) (q) : W 0 i q = (X i.val 0,V i.val 0) := by rw [hW]; rfl
  refine ⟨W,hA,hz,?_⟩
  obtain ⟨x,v,-,-,hu⟩ := Damping.Arcs.finite_arc_exists_unique hβ
    (fun i : I => c i.val) (fun i => Real.sqrt β * γ (c i.val)) (fun i => hd _ i.property)
    (fun i => X i.val 0) (fun i => V i.val 0) T
  have hw' := hu _ _ (fun i => by rw [hz]; exact ⟨rfl,rfl⟩) (h.central_solution hA)
  have hx' := hu _ _ (fun _ => ⟨rfl,rfl⟩) (Damping.Arcs.arc_restrict.mp hx)
  intro t ht i
  exact Prod.ext ((hw' t ht i).1.symm.trans (hx' t ht i).1)
    ((hw' t ht i).2.symm.trans (hx' t ht i).2)

end Kirchhoff.Weights.Phase.Atomic
