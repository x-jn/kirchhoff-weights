module

public import Kirchhoff.PDE.Escape
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Energy defects at a terminal time

For the law 1 + s the nonlinear energy on a finite set of modes is a
strictly increasing function of the two squared norms. The increment
when adding a finite packet is comparable to its quadratic mass. No
convergence of the separate displacement and velocity norms is assumed.
-/

noncomputable section
namespace Kirchhoff.Weights.Defect

open Filter Set
open scoped Topology

def mass (F : Finset ℕ) (a : ℕ → ℝ) : ℝ := ∑ n ∈ F, a n ^ 2

def core (X V : ℝ) : ℝ := V + X + X ^ 2 / 2

def cut (F : Finset ℕ) (a b : ℕ → ℝ) : ℝ := core (mass F a) (mass F b)

def total (a b : ℕ → ℝ) : ℝ := core (∑' n, a n ^ 2) (∑' n, b n ^ 2)

def Finite (a b : ℕ → ℝ) : Prop :=
  Summable (fun n => a n ^ 2) ∧ Summable (fun n => b n ^ 2)

variable {F G : Finset ℕ} {a b : ℕ → ℝ} {E : ℝ}

theorem mass_nonneg (F : Finset ℕ) (a : ℕ → ℝ) : 0 ≤ mass F a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mass_mono (h : F ⊆ G) (a : ℕ → ℝ) : mass F a ≤ mass G a :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

theorem linear_le_cut (F : Finset ℕ) (a b : ℕ → ℝ) : mass F a + mass F b ≤ cut F a b := by
  unfold cut core
  linarith only [sq_nonneg (mass F a)]

theorem cut_nonneg (F : Finset ℕ) (a b : ℕ → ℝ) : 0 ≤ cut F a b :=
  (add_nonneg (mass_nonneg _ _) (mass_nonneg _ _)).trans (linear_le_cut F a b)

theorem packet (h : F ⊆ G) (he : cut G a b ≤ E) :
    (∑ n ∈ G \ F, (a n ^ 2 + b n ^ 2)) ≤ cut G a b - cut F a b ∧
    cut G a b - cut F a b ≤ (1+E) * ∑ n ∈ G \ F, (a n ^ 2 + b n ^ 2) := by
  have h₁ := mass_mono h a
  have h₂ := mass_mono h b
  have h₃ := (linear_le_cut G a b).trans he
  have h₄ := mass_nonneg F a
  have h₅ := mass_nonneg G b
  have h₆ : 0 ≤ E := (cut_nonneg G a b).trans he
  have h₇ : mass G a + mass F a ≤ 2*E := by linarith only [h₁,h₃,h₅]
  rw [Finset.sum_add_distrib,Finset.sum_sdiff_eq_sub h,Finset.sum_sdiff_eq_sub h]
  change (mass G a - mass F a + (mass G b - mass F b) ≤ _ ∧
    _ ≤ (1+E)*(mass G a - mass F a + (mass G b - mass F b)))
  unfold cut core
  constructor
  · linarith only [pow_le_pow_left₀ h₄ h₁ 2]
  · linarith only [mul_le_mul_of_nonneg_right h₇ (sub_nonneg.mpr h₁),
      mul_nonneg h₆ (sub_nonneg.mpr h₂)]

theorem cut_mono (h : F ⊆ G) (a b : ℕ → ℝ) : cut F a b ≤ cut G a b :=
  sub_nonneg.mp ((Finset.sum_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
    (packet h (le_refl (cut G a b))).1)

theorem Finite.limit (hs : Finite a b) :
    Tendsto (fun F => cut F a b) atTop (𝓝 (total a b)) := by
  have hx : Tendsto (fun F => mass F a) atTop (𝓝 (∑' n, a n ^ 2)) := hs.1.hasSum
  have hv : Tendsto (fun F => mass F b) atTop (𝓝 (∑' n, b n ^ 2)) := hs.2.hasSum
  exact (hv.add hx).add ((hx.pow 2).div_const 2)

theorem Finite.bound (hs : Finite a b) (F : Finset ℕ) : cut F a b ≤ total a b := by
  refine ge_of_tendsto hs.limit ?_
  filter_upwards [eventually_ge_atTop F] with G hG
  exact cut_mono hG a b

variable {ι : Type*} {l : Filter ι} {x v : ι → ℕ → ℝ}

theorem mass_limit (hx : ∀ n, Tendsto (fun t => x t n) l (𝓝 (a n))) (F : Finset ℕ) :
    Tendsto (fun t => mass F (x t)) l (𝓝 (mass F a)) :=
  tendsto_finsetSum F fun n _ => (hx n).pow 2

theorem cut_limit (hx : ∀ n, Tendsto (fun t => x t n) l (𝓝 (a n)))
    (hv : ∀ n, Tendsto (fun t => v t n) l (𝓝 (b n))) (F : Finset ℕ) :
    Tendsto (fun t => cut F (x t) (v t)) l (𝓝 (cut F a b)) :=
  ((mass_limit hv F).add (mass_limit hx F)).add (((mass_limit hx F).pow 2).div_const 2)

theorem lower_semicontinuity [l.NeBot] (hs : ∀ᶠ t in l, Finite (x t) (v t))
    (hE : Tendsto (fun t => total (x t) (v t)) l (𝓝 E))
    (hx : ∀ n, Tendsto (fun t => x t n) l (𝓝 (a n)))
    (hv : ∀ n, Tendsto (fun t => v t n) l (𝓝 (b n))) :
    Finite a b ∧ total a b ≤ E := by
  have h (F : Finset ℕ) : cut F a b ≤ E :=
    le_of_tendsto_of_tendsto (cut_limit hx hv F) hE (hs.mono fun _ ht => ht.bound F)
  have ha : Finite a b := by
    constructor
    · refine summable_of_sum_le (c := E) (fun n => sq_nonneg _) (fun F => ?_)
      exact (le_add_of_nonneg_right (mass_nonneg F b)).trans ((linear_le_cut F a b).trans (h F))
    · refine summable_of_sum_le (c := E) (fun n => sq_nonneg _) (fun F => ?_)
      exact (le_add_of_nonneg_left (mass_nonneg F a)).trans ((linear_le_cut F a b).trans (h F))
  exact ⟨ha,le_of_tendsto ha.limit (Eventually.of_forall h)⟩

end Kirchhoff.Weights.Defect

