module

public import Unified.ZeroGlobal
public import Unified.ZeroModes
public import Weights.GlobalLimitPower

@[expose] public section

/-!
# Equivalence of the graph and counting-measure solutions at zero damping

Only L² membership of the initial representatives is needed. The first
frequency moment in the reverse direction follows from the solution's
membership in the graph space, also at time zero.
-/

noncomputable section
namespace Kirchhoff.Threshold.Zero

open Weights Set Filter MeasureTheory
open Damping.String (Solves)
open scoped Topology

variable {f g : ℝ → ℝ} {a b : ℝ → ℕ → ℝ}

open Dirichlet in
/-- The count solution is the actual Fourier transform of the physical
curves themselves, with the zero slot adjoined. -/
theorem lift_power {U V R X Y Q P : ℝ → H} (h : PowerEvolution U V R X Y Q P) :
    Solves (fun _ => 0) (Ici 0) (data (U 0)) (data (V 0))
      (lift (fun t => U t)) (lift (fun t => V t)) := by
  obtain ⟨u,v,ha,he,hs⟩ := h.canonical
  rw [data_eq (ha 0 le_rfl).1,data_eq (ha 0 le_rfl).2]
  refine ⟨rfl,rfl,(solves hs he).2.2.congr_modes (Measure.ae_count_iff.mpr ?_)⟩
  intro n t ht
  exact ⟨congrFun (data_eq (ha t ht).1).symm n,congrFun (data_eq (ha t ht).2).symm n⟩

theorem count_initial (h : Solves (fun _ => 0) (Ici 0) (data f) (data g) a b) :
    Summable (fun n => freq n * ((freq n * coeff f n)^2 + coeff g n ^ 2)) := by
  have hm := count_modes h
  refine (count_moment h 0 le_rfl).congr ?_
  intro n
  rw [(hm.at_zero n).1,(hm.at_zero n).2]

private theorem identically_zero {z : ℝ → ℝ} (hz : z 0 = 0)
    (hd : ∀ t ≥ 0, HasDerivWithinAt z 0 (Ici 0) t) (t : ℝ) (ht : 0 ≤ t) : z t = 0 := by
  have hc : ContinuousOn z (Icc 0 t) :=
    fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  exact (constant_of_has_deriv_right_zero hc
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht,le_rfl⟩).trans hz

theorem zero_component (h : Solves (fun _ => 0) (Ici 0) (data f) (data g) a b)
    (t : ℝ) (ht : 0 ≤ t) : a t 0 = 0 ∧ b t 0 = 0 := by
  have hm := (Measure.ae_count_iff.mp h.2.2.modes) 0
  have hv : ∀ s ≥ 0, b s 0 = 0 := by
    apply identically_zero (z := fun r => b r 0) hm.initialV
    intro s hs
    apply (hm.dv s hs).congr_deriv
    simp
  exact ⟨identically_zero (z := fun r => a r 0) hm.initialU
    (fun s hs => (hm.du s hs).congr_deriv (hv s hs)) t ht,hv t ht⟩

/-- Uniqueness includes the displacement at the dummy frequency. -/
theorem count_unique {c d : ℝ → ℕ → ℝ}
    (h : Solves (fun _ => 0) (Ici 0) (data f) (data g) a b)
    (h' : Solves (fun _ => 0) (Ici 0) (data f) (data g) c d)
    (t : ℝ) (ht : 0 ≤ t) : a t = c t ∧ b t = d t := by
  obtain ⟨hx,hv⟩ := (count_modes h).unique (count_modes h') (count_initial h) ht
  have h₀ := zero_component h t ht
  have h₁ := zero_component h' t ht
  constructor <;> funext n <;> cases n with
  | zero => first | exact h₀.1.trans h₁.1.symm | exact h₀.2.trans h₁.2.symm
  | succ n => first | exact mul_left_cancel₀ (freq_ne_zero n) (congrFun hx n) | exact congrFun hv n

theorem of_count (hf : MemLp f 2 stringMeasure) (hg : MemLp g 2 stringMeasure)
    (h : Solves (fun _ => 0) (Ici 0) (data f) (data g) a b) :
    GlobalString f g := by
  have hm := count_modes h
  have h₀ := count_initial h
  have hs : Summable (fun n => (freq n * coeff f n)^2 + coeff g n ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun n =>
      le_mul_of_one_le_left (by positivity) (by simp [freq])) h₀
  obtain ⟨u,v,he,hc⟩ := hm.realize hs
  have hu (t : ℝ) (ht : 0 ≤ t) (n : ℕ) := (hc t ht n).1
  have hv (t : ℝ) (ht : 0 ≤ t) (n : ℕ) := (hc t ht n).2
  obtain ⟨X,Y,Q,P,hX,hY,hQ,hP,cX,cY,cQ,cP,dQ,dP⟩ := hm.strong h₀
  refine ⟨u,v,?_,?_,he,X,Y,Q,P,?_,?_,?_,?_,cX,cY,cQ,cP,dQ,?_⟩
  · apply ae_of_coeff_eq (he 0 le_rfl).2.2.2.1 hf
    exact fun n => mul_left_cancel₀ (freq_ne_zero n) ((hu 0 le_rfl n).trans (hm.at_zero n).1)
  · apply ae_of_coeff_eq (he 0 le_rfl).2.2.2.2.1 hg
    exact fun n => (hv 0 le_rfl n).trans (hm.at_zero n).2
  · intro t ht n
    simp only [hu t ht,hX t ht]
  · intro t ht n
    simp only [hv t ht,hY t ht]
  · intro t ht n
    simp only [hu t ht,hQ t ht]
  · intro t ht n
    simp only [hv t ht,hP t ht]
  · intro t ht
    simp only [hu t ht]
    exact dP t ht

theorem global_iff_count (hf : MemLp f 2 stringMeasure) (hg : MemLp g 2 stringMeasure) :
    GlobalString f g ↔ ∃ a b : ℝ → ℕ → ℝ,
      Damping.Local.IsSolution Measure.count (fun n : ℕ => (n : ℝ)) (fun _ => 0)
        (fun s => 1+s) (Ici 0) 0 (data f) (data g) a b := by
  constructor
  · intro h
    obtain ⟨u,v,_,_,hs⟩ := of_global h
    exact ⟨lift u,lift v,hs.2.2⟩
  · rintro ⟨a,b,h⟩
    exact of_count hf hg (a := a) (b := b) ⟨rfl,rfl,h⟩

open Dirichlet in
theorem power_iff_count (hf : MemLp f 2 stringMeasure) (hg : MemLp g 2 stringMeasure) :
    (∃ U V R X Y Q P : ℝ → H,
      U 0 =ᵐ[stringMeasure] f ∧ V 0 =ᵐ[stringMeasure] g ∧ PowerEvolution U V R X Y Q P) ↔
      ∃ a b : ℝ → ℕ → ℝ,
      Damping.Local.IsSolution Measure.count (fun n : ℕ => (n : ℝ)) (fun _ => 0)
        (fun s => 1+s) (Ici 0) 0 (data f) (data g) a b :=
  globalString_iff_powerEvolution.symm.trans (global_iff_count hf hg)

end Kirchhoff.Threshold.Zero

