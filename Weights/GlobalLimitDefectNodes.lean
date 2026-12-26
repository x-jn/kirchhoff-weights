module

public import Weights.GlobalLimitDefectTrace

@[expose] public section

/-!
# From frequent high-frequency packets to a full terminal estimate

Only a positive quadratic mass is tested. Individual times can be
arbitrarily sparse. The proof compares the limiting nonlinear energy
with that of every finite truncation and gives an explicit bound for
the packet mass at all sufficiently late times.
-/

noncomputable section
namespace Kirchhoff.Weights.Defect

open Filter Set
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
    {x v : ι → ℕ → ℝ} {a b : ℕ → ℝ} {c d E : ℝ}

def Frequent (l : Filter ι) (x v : ι → ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ R : ℝ, ∃ᶠ t in l, ∃ F : Finset ℕ, (∀ n ∈ F, R ≤ freq n) ∧
    c ≤ ∑ n ∈ F, (x t n ^ 2 + v t n ^ 2)

theorem Frequent.of_subsequence [k.NeBot] {τ : κ → ι} (hτ : Tendsto τ k l)
    (he : Escape.Escapes k (fun i => x (τ i)) (fun i => v (τ i)) c) : Frequent l x v c := by
  intro R hR
  obtain ⟨i,hi,hni⟩ := ((he R).and (hτ.eventually hR)).exists
  exact hni hi

theorem Frequent.loss (hf : Frequent l x v c)
    (hs : ∀ᶠ t in l, Finite (x t) (v t)) (ha : Finite a b)
    (hE : Tendsto (fun t => total (x t) (v t)) l (𝓝 E))
    (hx : ∀ n, Tendsto (fun t => x t n) l (𝓝 (a n)))
    (hv : ∀ n, Tendsto (fun t => v t n) l (𝓝 (b n))) :
    total a b + c ≤ E := by
  apply le_of_tendsto (ha.limit.add_const c)
  refine Eventually.of_forall fun F => ?_
  apply le_of_tendsto_of_tendsto_of_frequently ((cut_limit hx hv F).add_const c) hE
  let R : ℝ := (F.sup id : ℕ) + (2 : ℝ)
  refine ((hf R).and_eventually hs).mono ?_
  rintro t ⟨⟨P,hP,hc⟩,ht⟩
  have hsub : P ⊆ (F ∪ P) \ F := by
    intro n hn
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hn,fun h => ?_⟩
    have hl : (n : ℝ) ≤ (F.sup id : ℕ) := Nat.cast_le.mpr (Finset.le_sup (f := id) h)
    have hr := hP n hn
    unfold R freq at hr
    linarith only [hl,hr]
  have hp := hc.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have h₁ := ht.bound (F ∪ P)
  have h₂ := (packet Finset.subset_union_left h₁).1
  linarith only [hp,h₁,h₂]

theorem escape_of_bound (hs : ∀ᶠ t in l, Finite (x t) (v t)) (ha : Finite a b)
    (hE : Tendsto (fun t => total (x t) (v t)) l (𝓝 E))
    (hx : ∀ n, Tendsto (fun t => x t n) l (𝓝 (a n)))
    (hv : ∀ n, Tendsto (fun t => v t n) l (𝓝 (b n)))
    (h : total a b + (1+E)*d < E) : Escape.Escapes l x v d := by
  intro R
  obtain ⟨N,hN⟩ := exists_nat_gt R
  let F := Finset.range N
  have hcut : cut F a b + (1+E)*d < E := (add_le_add (ha.bound F) (le_refl ((1+E)*d))).trans_lt h
  have ht := (cut_limit hx hv F).add ((hE.const_add 1).mul_const d)
  filter_upwards [hs,ht.eventually_lt hE hcut] with t hfin hlow
  obtain ⟨G,hG,hGF⟩ := ((hfin.limit.eventually (eventually_gt_nhds hlow)).and
    (eventually_ge_atTop F)).exists
  refine ⟨G \ F,?_,?_⟩
  · intro n hn
    have hn' : N ≤ n := le_of_not_gt (fun h => (Finset.mem_sdiff.mp hn).2 (Finset.mem_range.mpr h))
    exact hN.le.trans ((Nat.cast_le.mpr hn').trans (le_add_of_nonneg_right zero_le_one))
  have h₀ := (cut_nonneg G (x t) (v t)).trans (hfin.bound G)
  apply le_of_mul_le_mul_left _ (show 0 < 1 + total (x t) (v t) by positivity)
  refine le_trans ?_ (packet hGF (hfin.bound G)).2
  linarith only [hG]

theorem Frequent.upgrade [l.NeBot] (hf : Frequent l x v c)
    (hs : ∀ᶠ t in l, Finite (x t) (v t))
    (hE : Tendsto (fun t => total (x t) (v t)) l (𝓝 E))
    (hx : ∀ n, Tendsto (fun t => x t n) l (𝓝 (a n)))
    (hv : ∀ n, Tendsto (fun t => v t n) l (𝓝 (b n))) (hd : (1+E)*d < c) :
    Escape.Escapes l x v d := by
  have ha := (lower_semicontinuity hs hE hx hv).1
  apply escape_of_bound hs ha hE hx hv
  linarith only [hd,hf.loss hs ha hE hx hv]

end Kirchhoff.Weights.Defect

