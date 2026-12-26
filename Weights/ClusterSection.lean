module

public import Weights.ClusterFlow
public import Weights.ClusterPackets
public import Weights.ClusterReconstruction

@[expose] public section

/-!
# The actual one-step rule for a central path

The missing velocity is recovered using the chosen sign and the
prescribed value of the total energy. The nonlinear equation is then
solved throughout the given time window. The resulting kernel is
continuous for every continuous choice of the stopping time in that
window.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]

def restored (low : ι) (θ β E : ℝ) (z : ι → Pair) (h : Curves Ω) : ι → Pair :=
  replaceV low z (sectionVelocity ν low θ β E z h)

def sectionInput (low : ι) (θ β E : ℝ) (z : ι → Pair) (h : Curves Ω) : Curves Ω :=
  assemble (restored ν low θ β E z h) h

theorem sectionInput_energy (low : ι) {θ β E : ℝ} (z : ι → Pair) (h : Curves Ω)
    (hθ : θ^2 = 1) (hd : 0 ≤ E - energy ν β (replaceV low z 0) h + (meanV ν low h)^2) :
    energy ν β 0 (sectionInput ν low θ β E z h) = E := by
  rw [sectionInput, energy_assemble]
  exact sectionVelocity_energy ν low z h hθ hd

theorem restored_of_energy (low : ι) {θ β E : ℝ} (z : ι → Pair) (h : Curves Ω)
    (hθ : θ^2 = 1) (he : energy ν β z h = E)
    (hs : 0 ≤ θ*((z low).2 + meanV ν low h)) :
    restored ν low θ β E z h = z := by
  rw [restored,← sectionVelocity_eq ν low z h hθ he hs,replaceV_self]

variable {X : Type*} [TopologicalSpace X] {z : X → ι → Pair} {h : X → Curves Ω}
  {E d : X → ℝ}

theorem continuous_restored (low : ι) (θ β : ℝ) (hE : Continuous E)
    (hz : Continuous z) (hh : Continuous h) :
    Continuous (fun x => restored ν low θ β (E x) (z x) (h x)) := by
  have hv := sectionVelocity_continuous ν low θ β (z := z) (h := h)
    (continuous_pi_iff.mp hz) (continuous_pi_iff.mp hh) hE
  refine continuous_pi ?_
  intro j
  by_cases hj : j = low
  · subst j
    simpa only [restored,replaceV,ite_true] using (continuous_pi_iff.mp hz low).fst.prodMk hv
  simpa [restored,replaceV,hj] using continuous_pi_iff.mp hz j

theorem continuous_sectionInput (low : ι) (θ β : ℝ) (hE : Continuous E)
    (hz : Continuous z) (hh : Continuous h) :
    Continuous (fun x => sectionInput ν low θ β (E x) (z x) (h x)) :=
  assemble_continuous (continuous_pi_iff.mp (continuous_restored ν low θ β hE hz hh)) hh

variable {ν} {β T : ℝ} {p : Curves Ω}
  (hβ : 0 ≤ β) (hp : dissipative ν p) (hT : 0 ≤ T)

/-- A globally defined rule even when the intended time of flight
is prescribed only on the section tube. -/
def clip (T d : ℝ) := max 0 (min d T)

theorem clip_mem (hT : 0 ≤ T) (d : ℝ) : clip T d ∈ Icc 0 T :=
  ⟨le_max_left _ _,max_le hT (min_le_right _ _)⟩

theorem clip_eq {d : ℝ} (hd : d ∈ Icc 0 T) : clip T d = d :=
  by rw [clip,min_eq_left hd.2,max_eq_right hd.1]

theorem continuous_clip (T : ℝ) : Continuous (clip T) :=
  continuous_const.max (continuous_id.min continuous_const)

def flight (ρ d : ℝ) (u : Curves Ω) : UnitArc Pair := by
  refine ⟨fun t => generator (ρ • (clip T d,
    clip T d * coefficient ν β (flow hβ hp hT u (clip T d * t.val)))),?_⟩
  have hm : ∀ t : ↥(Icc (0:ℝ) 1), clip T d * t.val ∈ Icc 0 T :=
    fun t => Icc_subset_Icc_right (clip_mem hT d).2 (scaled_mem (clip_mem hT d).1 t.property)
  have hh := flow_continuous hβ hp hT (continuous_const (y := u))
    (continuous_const.mul continuous_subtypeVal) hm
  exact continuous_generator.comp ((continuous_const.prodMk
    (continuous_const.mul ((continuous_coefficient ν β).comp hh))).const_smul ρ)

theorem flight_apply (ρ : ℝ) {d : ℝ} (hd : d ∈ Icc 0 T) (u : Curves Ω)
    (t : ↥(Icc (0:ℝ) 1)) :
    flight hβ hp hT ρ d u t = generator (ρ • (d,
      d * coefficient ν β (flow hβ hp hT u (d*t.val)))) := by
  simp only [flight,ContinuousMap.coe_mk,clip_eq hd]

theorem continuous_flight (ρ : ℝ) {u : X → Curves Ω} (hu : Continuous u) (hd : Continuous d) :
    Continuous (fun x => flight hβ hp hT ρ (d x) (u x)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let Y := X × ↥(Icc (0:ℝ) 1)
  have hc : Continuous (fun q : Y => clip T (d q.1)) :=
    (continuous_clip T).comp (hd.comp continuous_fst)
  have htime := hc.mul (continuous_subtypeVal.comp continuous_snd)
  have hm (q : Y) : clip T (d q.1) * q.2.val ∈ Icc 0 T :=
    Icc_subset_Icc_right (clip_mem hT _).2 (scaled_mem (clip_mem hT _).1 q.2.property)
  have hx := flow_continuous hβ hp hT (hu.comp continuous_fst) htime hm
  exact continuous_generator.comp
    ((hc.prodMk (hc.mul ((continuous_coefficient ν β).comp hx))).const_smul ρ)

theorem continuous_section_flight (low : ι) (θ ρ : ℝ) (hE : Continuous E)
    (hz : Continuous z) (hh : Continuous h) (hd : Continuous d) :
    Continuous (fun x => flight hβ hp hT ρ (d x)
      (sectionInput ν low θ β (E x) (z x) (h x))) :=
  continuous_flight hβ hp hT ρ (continuous_sectionInput ν low θ β hE hz hh) hd

end Kirchhoff.Weights.Cluster
