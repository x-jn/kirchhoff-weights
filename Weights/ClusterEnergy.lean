module

public import Weights.ClusterMoments
public import Weights.ClusterRoot

@[expose] public section

/-!
# Energy and the reconstructed low velocity

For any finite family of compact parameter sets carrying probability
measures, changing the central low velocity contributes a quadratic
term and one linear term involving the actual mean velocity deviation.
Hence the missing central coordinate is fixed by the energy and the
choice of crossing. The energy here is allowed to vary between nodes.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open MeasureTheory Finset
open scoped Classical

variable {ι : Type*} {Ω : ι → Type*} [∀ j, TopologicalSpace (Ω j)]

abbrev Curves (Ω : ι → Type*) [∀ j, TopologicalSpace (Ω j)] := ∀ j, C(Ω j, Pair)

/-- Only the low central velocity is replaced. -/
def replaceV (low : ι) (z : ι → Pair) (v : ℝ) : ι → Pair :=
  fun j => ((z j).1, if j = low then v else (z j).2)

theorem replaceV_self (low : ι) (z : ι → Pair) : replaceV low z (z low).2 = z := by
  funext i
  by_cases h : i = low
  · subst i
    simp [replaceV]
  simp [replaceV,h]

theorem replaceV_eq {low : ι} {z w : ι → Pair}
    (hx : (z low).1 = (w low).1) (hz : ∀ j, j ≠ low → z j = w j) (v : ℝ) :
    replaceV low z v = replaceV low w v := by
  funext i
  by_cases hi : i = low
  · subst i
    simp [replaceV,hx]
  simp [replaceV,hi,hz i hi]

variable [∀ j, CompactSpace (Ω j)] [∀ j, MeasurableSpace (Ω j)]
  [∀ j, OpensMeasurableSpace (Ω j)] (ν : ∀ j, Measure (Ω j))
  [∀ j, IsProbabilityMeasure (ν j)]

def meanV (low : ι) (h : Curves Ω) : ℝ := average (ν low) (second (h low))

theorem meanV_bound (low : ι) (h : Curves Ω) : |meanV ν low h| ≤ ‖h low‖ :=
  (average_bound _ _).trans (second_norm _)

theorem meanV_sub_bound (low : ι) (h g : Curves Ω) :
    |meanV ν low h - meanV ν low g| ≤ ‖h low - g low‖ := by
  unfold meanV
  refine (average_sub_bound _ _ _).trans ?_
  rw [← map_sub]
  exact second_norm _

variable [Fintype ι]

def strain (z : ι → Pair) (h : Curves Ω) : ℝ :=
  ∑ j, moment (ν j) (z j).1 (first (h j))

def kinetic (z : ι → Pair) (h : Curves Ω) : ℝ :=
  ∑ j, moment (ν j) (z j).2 (second (h j))

def potential (β x : ℝ) := β*x + (1/2)*x^2

def energy (β : ℝ) (z : ι → Pair) (h : Curves Ω) : ℝ :=
  kinetic ν z h + potential β (strain ν z h)

theorem strain_integral (z : ι → Pair) (h : Curves Ω) :
    strain ν z h = ∑ j, ∫ ω, ((z j).1 + (h j ω).1)^2 ∂ν j :=
  sum_congr rfl fun _ _ => moment_integral _ _ _

theorem kinetic_integral (z : ι → Pair) (h : Curves Ω) :
    kinetic ν z h = ∑ j, ∫ ω, ((z j).2 + (h j ω).2)^2 ∂ν j :=
  sum_congr rfl fun _ _ => moment_integral _ _ _

theorem strain_nonneg (z : ι → Pair) (h : Curves Ω) : 0 ≤ strain ν z h :=
  sum_nonneg fun _ _ => moment_nonneg _ _ _

theorem kinetic_nonneg (z : ι → Pair) (h : Curves Ω) : 0 ≤ kinetic ν z h :=
  sum_nonneg fun _ _ => moment_nonneg _ _ _

theorem kinetic_replaceV (low : ι) (z : ι → Pair) (h : Curves Ω) (v : ℝ) :
    kinetic ν (replaceV low z v) h - kinetic ν (replaceV low z 0) h =
      v^2 + 2*meanV ν low h*v := by
  unfold kinetic
  rw [← sum_sub_distrib, sum_eq_single low]
  · simp only [replaceV, ite_true, moment, meanV]
    ring
  · intro j _ hj
    simp only [replaceV, ite_eq_right hj, sub_self]
  simp

theorem energy_replaceV (low : ι) (β : ℝ) (z : ι → Pair) (h : Curves Ω) (v : ℝ) :
    energy ν β (replaceV low z v) h =
      energy ν β (replaceV low z 0) h + v^2 + 2*meanV ν low h*v := by
  have hs : strain ν (replaceV low z v) h = strain ν (replaceV low z 0) h := rfl
  rw [energy, energy, hs]
  linarith [kinetic_replaceV ν low z h v]

def sectionVelocity (low : ι) (θ β E : ℝ) (z : ι → Pair) (h : Curves Ω) :=
  lowRoot θ E (meanV ν low h) (energy ν β (replaceV low z 0) h)

theorem sectionVelocity_energy {θ E β : ℝ} (low : ι) (z : ι → Pair) (h : Curves Ω)
    (hθ : θ^2 = 1)
    (hd : 0 ≤ E - energy ν β (replaceV low z 0) h + (meanV ν low h)^2) :
    energy ν β (replaceV low z (sectionVelocity ν low θ β E z h)) h = E := by
  rw [energy_replaceV]
  exact lowRoot_energy hθ hd

theorem sectionVelocity_eq {θ E β : ℝ} (low : ι) (z : ι → Pair) (h : Curves Ω)
    (hθ : θ^2 = 1) (he : energy ν β z h = E) (hs : 0 ≤ θ * ((z low).2 + meanV ν low h)) :
    (z low).2 = sectionVelocity ν low θ β E z h := by
  apply lowRoot_unique hθ hs
  rw [← energy_replaceV, replaceV_self, he]

theorem central_unique {θ β : ℝ} (low : ι) (z w : ι → Pair) (h : Curves Ω)
    (hθ : θ^2 = 1) (hx : (z low).1 = (w low).1)
    (hz : ∀ j, j ≠ low → z j = w j) (he : energy ν β z h = energy ν β w h)
    (hs : 0 ≤ θ * ((z low).2 + meanV ν low h))
    (ht : 0 ≤ θ * ((w low).2 + meanV ν low h)) :
    z = w := by
  have e : (z low).2 = (w low).2 := by
    rw [sectionVelocity_eq ν low z h hθ he hs,
      sectionVelocity_eq ν low w h hθ (β := β) rfl ht]
    unfold sectionVelocity
    rw [replaceV_eq hx hz]
  funext j
  by_cases hj : j = low
  · subst j
    exact Prod.ext hx e
  exact hz j hj

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {z : X → ι → Pair} {h : X → Curves Ω} {n : WithTop ℕ∞}

theorem energy_smooth (β : ℝ)
    (hz : ∀ j, ContDiff ℝ n (fun x => z x j))
    (hh : ∀ j, ContDiff ℝ n (fun x => h x j)) :
    ContDiff ℝ n (fun x => energy ν β (z x) (h x)) := by
  have hs : ContDiff ℝ n (fun x => strain ν (z x) (h x)) := by
    apply ContDiff.sum
    intro j _
    exact moment_smooth _ (hz j).fst ((first (Ω := Ω j)).contDiff.comp (hh j))
  have hv : ContDiff ℝ n (fun x => kinetic ν (z x) (h x)) := by
    apply ContDiff.sum
    intro j _
    exact moment_smooth _ (hz j).snd ((second (Ω := Ω j)).contDiff.comp (hh j))
  exact hv.add ((contDiff_const.mul hs).add (contDiff_const.mul (hs.pow 2)))

theorem sectionVelocity_smooth (low : ι) (θ β : ℝ) {E : X → ℝ} {x : X}
    (hz : ∀ j, ContDiff ℝ n (fun y => z y j))
    (hh : ∀ j, ContDiff ℝ n (fun y => h y j)) (hE : ContDiff ℝ n E)
    (hd : 0 < E x - energy ν β (replaceV low (z x) 0) (h x) + (meanV ν low (h x))^2) :
    ContDiffAt ℝ n (fun y => sectionVelocity ν low θ β (E y) (z y) (h y)) x := by
  have hz' : ∀ j, ContDiff ℝ n (fun y => replaceV low (z y) 0 j) := by
    intro j
    by_cases hj : j = low
    · subst j
      simpa [replaceV] using (hz low).fst.prodMk (contDiff_const (c := (0:ℝ)))
    simpa [replaceV,hj] using hz j
  have hb := energy_smooth ν β hz' hh
  have hm : ContDiff ℝ n (fun y => meanV ν low (h y)) :=
    (average (ν low)).contDiff.comp ((second (Ω := Ω low)).contDiff.comp (hh low))
  have hrad := ((hE.sub hb).add (hm.pow 2)).contDiffAt (x := x)
  exact (contDiffAt_const.mul (hrad.sqrt hd.ne')).sub hm.contDiffAt

end Smooth

section Continuous

variable {X : Type*} [TopologicalSpace X] {z : X → ι → Pair} {h : X → Curves Ω}

theorem energy_continuous (β : ℝ)
    (hz : ∀ j, Continuous (fun x => z x j))
    (hh : ∀ j, Continuous (fun x => h x j)) :
    Continuous (fun x => energy ν β (z x) (h x)) := by
  have hs : Continuous (fun x => strain ν (z x) (h x)) := by
    apply continuous_finsetSum
    intro j _
    have hf := (first (Ω := Ω j)).continuous.comp (hh j)
    have ha := (average (ν j)).continuous
    exact (((hz j).fst.pow 2).add ((continuous_const.mul (hz j).fst).mul (ha.comp hf))).add
      (ha.comp (hf.mul hf))
  have hv : Continuous (fun x => kinetic ν (z x) (h x)) := by
    apply continuous_finsetSum
    intro j _
    have hf := (second (Ω := Ω j)).continuous.comp (hh j)
    have ha := (average (ν j)).continuous
    exact (((hz j).snd.pow 2).add ((continuous_const.mul (hz j).snd).mul (ha.comp hf))).add
      (ha.comp (hf.mul hf))
  exact hv.add ((continuous_const.mul hs).add (continuous_const.mul (hs.pow 2)))

theorem sectionVelocity_continuous (low : ι) (θ β : ℝ) {E : X → ℝ}
    (hz : ∀ j, Continuous (fun x => z x j))
    (hh : ∀ j, Continuous (fun x => h x j)) (hE : Continuous E) :
    Continuous (fun x => sectionVelocity ν low θ β (E x) (z x) (h x)) := by
  have hz' : ∀ j, Continuous (fun x => replaceV low (z x) 0 j) := by
    intro j
    by_cases hj : j = low
    · subst j
      simpa [replaceV] using (hz low).fst.prodMk (continuous_const (y := (0:ℝ)))
    simpa [replaceV,hj] using hz j
  have hb := energy_continuous ν β hz' hh
  have hm : Continuous (fun x => meanV ν low (h x)) :=
    (average (ν low)).continuous.comp ((second (Ω := Ω low)).continuous.comp (hh low))
  exact (continuous_const.mul (Real.continuous_sqrt.comp ((hE.sub hb).add (hm.pow 2)))).sub hm

end Continuous

end Kirchhoff.Weights.Cluster
