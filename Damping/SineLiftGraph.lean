module

public import Damping.StringDefs
public import Kirchhoff.PDE.Reconstruction
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

/-!
# The graph topology of rapidly converging sine expansions

We insert the zero slot used by the count-measure model. The graph distance
is an actual integral and tends to zero by a local common majorant of its
series. Neither a uniform moment at the singular time nor a bound on
frequency derivatives of the damping is needed.
-/

noncomputable section
open Set Filter MeasureTheory Kirchhoff
open scoped Topology

namespace Damping.String

/-- Slot zero is zero. Every other slot contains the corresponding
positive-frequency mode in the normalized real sine basis. -/
def slots (f : ℝ → ℕ → ℝ) (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => f t n

@[simp] theorem slots_zero (f : ℝ → ℕ → ℝ) (t : ℝ) : slots f t 0 = 0 := rfl
@[simp] theorem slots_succ (f : ℝ → ℕ → ℝ) (t : ℝ) (n : ℕ) :
    slots f t (n+1) = f t n := rfl

/-- Recover the displacement modes from those of the half-power. -/
def unweight (x : ℝ → ℕ → ℝ) : ℝ → ℕ → ℝ :=
  slots (fun s n => x s n / freq n)

namespace Lift

variable {T t : ℝ} {a b : ℝ → ℕ → ℝ}

theorem count_sum {f : ℕ → ℝ} (hz : f 0 = 0)
    (hs : Summable (fun n => f (n+1))) :
    Integrable f Measure.count ∧
      (∫ n, f n ∂Measure.count) = ∑' n, f (n+1) := by
  have hall := (summable_nat_add_iff 1).mp hs
  have hi : Integrable f Measure.count := integrable_count_iff.mpr hall.norm
  refine ⟨hi, ?_⟩
  rw [integral_countable hi]
  simpa only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    hz, zero_add] using hall.tsum_eq_zero_add

def graph (p q : ℝ → ℕ → ℝ) (s : ℝ) (n : ℕ) : ℝ :=
  p s n ^ 2 + (1 + freq n) * ((freq n * p s n)^2 + q s n ^ 2)

theorem rapid_density (ha : RapidOn T a) (hb : RapidOn T b) :
    RapidOn T (fun s n => (1 + freq n) * ((freq n * a s n)^2 + b s n ^ 2)) := by
  have h := ha.mul_freq.square.add hb.square
  exact (h.add h.mul_freq).congr fun _ _ _ => by ring

theorem rapid_graph (ha : RapidOn T a) (hb : RapidOn T b) :
    RapidOn T (graph a b) :=
  ha.square.add (rapid_density ha hb)

theorem domain (ha : RapidOn T a) (hb : RapidOn T b) (ht : t ∈ Ico 0 T) :
    Local.InDomain Measure.count (fun n : ℕ => (n : ℝ)) (slots a t) (slots b t) := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable,
    (measurable_of_countable _).aestronglyMeasurable, ?_, ?_⟩
  · refine (count_sum (f := fun n => ‖slots a t n‖ ^ 2) (by simp) ?_).1
    simpa only [slots_succ, Real.norm_eq_abs, sq_abs] using ha.square.summable ht
  · refine (count_sum (f := fun n => Local.density (n : ℝ) (slots a t n) (slots b t n))
      (by simp [Local.density]) ?_).1
    simpa only [Local.density, slots_succ, smul_eq_mul, Real.norm_eq_abs, sq_abs,
      Nat.cast_add, Nat.cast_one, freq] using (rapid_density ha hb).summable ht

def delta (f : ℝ → ℕ → ℝ) (t s : ℝ) (n : ℕ) := f s n - f t n

theorem rapid_delta (ha : RapidOn T a) (ht : t ∈ Ico 0 T) :
    RapidOn T (delta a t) := by
  have hc : RapidOn T (fun _ => a t) := by
    intro τ _ k
    obtain ⟨M, hm, hM⟩ := ha t ht k
    exact ⟨M, hm, fun _ _ n => hM t ⟨ht.1, le_rfl⟩ n⟩
  exact (ha.add (hc.const_mul (-1))).congr fun _ _ _ => by unfold delta; ring

theorem graph_distance (ha : RapidOn T a) (hb : RapidOn T b)
    (ht : t ∈ Ico 0 T) {s : ℝ} (hs : s ∈ Ico 0 T) :
    (∫ n : ℕ, (‖slots a s n - slots a t n‖ ^ 2 +
      Local.density (n : ℝ) (slots a s n - slots a t n) (slots b s n - slots b t n))
      ∂Measure.count) = ∑' n, graph (delta a t) (delta b t) s n := by
  let F := fun n : ℕ => ‖slots a s n - slots a t n‖ ^ 2 +
    Local.density (n : ℝ) (slots a s n - slots a t n) (slots b s n - slots b t n)
  have hz : F 0 = 0 := by simp [F, Local.density]
  have he (n : ℕ) : graph (delta a t) (delta b t) s n = F (n+1) := by
    simp only [F, Local.density, graph, delta, freq, slots_succ, smul_eq_mul,
      Real.norm_eq_abs, sq_abs, Nat.cast_add, Nat.cast_one]
  have h := (rapid_graph (rapid_delta ha ht) (rapid_delta hb ht)).summable hs
  exact (count_sum hz (h.congr he)).2.trans (tsum_congr fun n => (he n).symm)

theorem graph_continuity (ha : RapidOn T a) (hb : RapidOn T b)
    (hca : ∀ n, ContinuousOn (fun s => a s n) (Ico 0 T))
    (hcb : ∀ n, ContinuousOn (fun s => b s n) (Ico 0 T))
    (ht : t ∈ Ico 0 T) :
    Tendsto (fun s => ∫ n : ℕ, (‖slots a s n - slots a t n‖ ^ 2 +
      Local.density (n : ℝ) (slots a s n - slots a t n) (slots b s n - slots b t n))
      ∂Measure.count) (𝓝[Ico 0 T] t) (𝓝 0) := by
  let F := graph (delta a t) (delta b t)
  obtain ⟨τ, htτ, hτ⟩ := exists_between ht.2
  have hτ' : τ ∈ Ico 0 T := ⟨ht.1.trans htτ.le, hτ⟩
  obtain ⟨M, hM, hbound⟩ := (rapid_graph (rapid_delta ha ht) (rapid_delta hb ht)).majorant hτ'
  have hbnd : ∀ᶠ s in 𝓝[Ico 0 T] t, ∀ n, ‖F s n‖ ≤ M n := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htτ)]
      with s hs hsτ using hbound s ⟨hs.1, hsτ⟩
  have hp (n : ℕ) : Tendsto (fun s => F s n) (𝓝[Ico 0 T] t) (𝓝 0) := by
    have h₁ : Tendsto (fun s => delta a t s n) (𝓝[Ico 0 T] t) (𝓝 0) := by
      simpa [delta] using ((hca n t ht).tendsto.sub_const (a t n))
    have h₂ : Tendsto (fun s => delta b t s n) (𝓝[Ico 0 T] t) (𝓝 0) := by
      simpa [delta] using ((hcb n t ht).tendsto.sub_const (b t n))
    simpa [F, graph] using ((h₁.pow 2).add
      ((((h₁.const_mul (freq n)).pow 2).add (h₂.pow 2)).const_mul (1 + freq n)))
  have H := tendsto_tsum_of_dominated_convergence (f := F) (g := fun _ => 0) hM hp hbnd
  rw [tsum_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs using (graph_distance ha hb ht hs).symm

end Lift
end Damping.String
