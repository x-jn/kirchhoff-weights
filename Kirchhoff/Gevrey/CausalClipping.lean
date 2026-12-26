module

public import Kirchhoff.Gevrey.CausalBand
public import Kirchhoff.Gevrey.ClippingBand

@[expose] public section

/-!
# Removal of clipping for the causally selected counts

The data supplied by a finite fixed point consist of its accumulated
angles, actual oriented transfers and positive divisors. A uniform error
on the individual signed, normalized half-stays suffices. The constants
are chosen in advance and there is no uniqueness hypothesis on the
clipped fixed points. The empty band is included.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Causal

open Cascade Cascade.BandLimit Cascade.Directions
open Cascade.Products (segment segment_succ)
open Cascade.BandLimit.Model (travel width size first)
open scoped Classical InnerProduct

variable {M : Model} {K N : ℕ} {i : Label} {x : Run} {d : BandSide} {b τ : ℝ}

/-- Uniformity over *all* accumulated angles, including before selection. -/
theorem half_bound (h : M.FiniteTypes K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p i r, r/2 ∈ bands K i → ‖half M p i r‖ ≤ C := by
  obtain ⟨c⟩ := constants h
  obtain ⟨D,hD,hf⟩ := h.factor_upper
  have hb := c.pos
  refine ⟨max D (c.B^2), hD.trans (le_max_left ..), ?_⟩
  intro p i r hr
  by_cases hh : M.H i (halfMark r)
  · have he : half M p i r = M.factor (fun _ => 0) i r := by simp [half, Model.factor, hh]
    rw [he]
    exact (hf _ _ hr _).trans (le_max_left ..)
  · have ht := (Elliptic.norm_turn_le (Elliptic.J (M.U i (halfMark r))) (p i r)).trans
      (c.ell _ _ hr hh).2
    have hd := c.fixed _ _ hr hh
    refine le_trans ?_ (le_max_right ..)
    simp only [half, ite_eq_right hh, sq]
    split
    · exact (norm_mul_le ..).trans (mul_le_mul hd ht (norm_nonneg _) hb.le)
    · exact (norm_mul_le ..).trans (mul_le_mul ht hd (norm_nonneg _) hb.le)

/-- A direct finite-product estimate, with length measured in half-stays. -/
theorem product_difference {A B : ℕ → Op} {r n : ℕ} {C : ℝ}
    (hC : 1 ≤ C) (hτ : 0 ≤ τ) (hs : τ ≤ 1)
    (h : ∀ j, r ≤ j → j < r+n → ‖A j‖ ≤ C ∧ ‖B j - A j‖ ≤ τ) :
    ‖segment A r n‖ ≤ (2*(C+1))^n ∧
      ‖segment B r n - segment A r n‖ ≤ τ * (2*(C+1))^n := by
  have hc := zero_lt_one.trans_le hC
  induction n with
  | zero => simp [hτ]
  | succ n ih =>
    obtain ⟨hA,hΔ⟩ := h (r+n) (by omega) (by omega)
    obtain ⟨hprev,hprev'⟩ := ih (fun j hj hj' => h j hj (by omega))
    have hB : ‖B (r+n)‖ ≤ C+1 :=
      (norm_le_norm_sub_add _ (A (r+n))).trans (by linarith only [hA,hΔ,hs])
    rw [segment_succ, segment_succ, pow_succ']
    constructor
    · exact (norm_mul_le ..).trans (mul_le_mul (hA.trans (by linarith))
        hprev (norm_nonneg _) (by positivity))
    · rw [show B (r+n) * segment B r n - A (r+n) * segment A r n =
        B (r+n) * (segment B r n - segment A r n) +
        (B (r+n) - A (r+n)) * segment A r n by rw [mul_sub, sub_mul]; abel]
      apply (norm_add_le ..).trans
      refine (add_le_add ((norm_mul_le ..).trans (mul_le_mul hB hprev' (norm_nonneg _)
        (by positivity))) ((norm_mul_le ..).trans
          (mul_le_mul hΔ hprev (norm_nonneg _) hτ))).trans ?_
      linarith only [show 0 ≤ C * τ * (2*(C+1))^n by positivity]

/-- Half-stay accuracy is chosen uniformly over all packets, solutions,
cutoffs, counts and signs. -/
theorem travel_accuracy (h : M.FiniteTypes K) (hb : 0 < b) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (p : Phases) (N : ℕ) (i : Label) (d : BandSide) (A : ℕ → Op),
      (∀ j, first K i d ≤ j → j < first K i d + size K N i d →
        ‖A j - half M p i j‖ ≤ τ) →
      ‖travel A K N i d - travel (half M p i) K N i d‖ ≤ b := by
  obtain ⟨C,hC,hhalf⟩ := half_bound h
  have hc := zero_lt_one.trans_le hC
  let L := 2*(C+1)
  have hl : 1 ≤ L := by unfold L; linarith
  have hp := zero_lt_one.trans_le hl
  let τ := min 1 (b / L^(width K))
  have hτ : 0 < τ := by unfold τ; positivity
  refine ⟨τ,hτ,?_⟩
  intro p N i d A ha
  rw [Model.travel, Model.travel, Model.norm_orientBand_sub]
  have h₁ := product_difference (r := first K i d) (n := size K N i d)
    (A := half M p i) (B := A) hC hτ.le (min_le_left ..)
    (fun j hj hu => ⟨hhalf p i j (Model.covered i K N d hj hu), ha j hj hu⟩)
  exact h₁.2.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hl (Model.size_le K N i d)) hτ.le).trans
      ((le_div_iff₀ (pow_pos hp _)).mp (min_le_right ..)))

/-- Actual steps are enumerated in the direction from the outer end to
the switch. The individual half factors in `Fits` use chronological order. -/
structure Band where
  F : ℕ → Op
  g : ℕ → ℝ
  steps : ℕ
  e : Plane

namespace Band

variable (P : Band)

def normalized := Clipping.block P.F P.g P.steps

def boundary (b : ℝ) := Clipping.shear b P.normalized P.e

def value (b : ℝ) (z : Plane) := Clipping.fill b P.F P.g P.steps P.e z

/-- The physical identification is needed only on the retained interval.
The sign absorbs the signed hyperbolic normalizations. -/
structure Fits (M : Model) (K : ℕ) (x : Run) (i : Label) (d : BandSide)
    (τ : ℝ) (P : Band) : Prop where
  unit : ‖P.e‖ = 1
  positive : ∀ j, 1 ≤ P.g j
  empty : size K x.cutoff i d = 0 → P.steps = 0
  model : size K x.cutoff i d ≠ 0 →
    M.Inner i d P.e ∧ ∃ (σ : ℝ) (A : ℕ → Op), |σ| = 1 ∧
      σ • P.normalized = travel A K x.cutoff i d ∧
      ∀ j, first K i d ≤ j → j < first K i d + size K x.cutoff i d →
        ‖A j - half M x.phase i j‖ ≤ τ

/-- Simultaneous deactivation of the endpoint and propagation modifications. -/
structure Exact (b : ℝ) (P : Band) : Prop where
  lower : 2 * b ≤ ‖(P.normalized†) P.e‖
  line_eq : line (P.boundary b) P.e = line (segment P.F 0 P.steps) P.e
  perp_eq : perp (P.boundary b) P.e = perp (segment P.F 0 P.steps) P.e
  step : ∀ z ∈ line (P.boundary b) P.e, ∀ k < P.steps,
    P.F k (P.value b z k) = P.value b z (k+1)
  propagation : (∀ j, (P.F j).det = 1) →
    ∀ z ∈ line (P.boundary b) P.e, ∀ k ≤ P.steps, P.value b z k = Directions.extend P.F P.steps z k

theorem exact_of_lower (hb : 0 < b) (he : ‖P.e‖ = 1) (hg : ∀ j, 1 ≤ P.g j)
    (hl : 2*b ≤ ‖(P.normalized†) P.e‖) : Exact b P := by
  have ht : b ≤ ‖((Clipping.block P.F P.g P.steps)†) P.e‖ := (show b ≤ 2*b by linarith).trans hl
  exact ⟨hl, Clipping.band_line_exact hb he hg ht, Clipping.band_perp_exact hb he hg ht,
    fun _ hz k _ => Clipping.fill_step_exact hb he hg ht hz k,
    fun hd _ hz _ hk => Clipping.fill_eq_extend hb he hg hd ht hz hk⟩

end Band

/-- Every clipped fixed point on the chosen schedule satisfies every
passive step, including the last step at a switch. The tolerances and the
clipping floor are independent of the unbounded list of integer counts. -/
theorem select_exact (h : M.FiniteTypes K) :
    ∃ ε τ c b : ℝ, 0 < ε ∧ 0 < τ ∧ 0 < c ∧ 0 < b ∧ b ≤ 1/4 ∧
      ∀ (base : ℕ → ℕ) (runs : Set Run), Comparison M K base runs ε →
      ∃ n : ℕ → ℕ, Window K base n ∧
        ∀ x ∈ runs, x.count = n →
          (∀ m, ∀ t ∈ finiteTests K x.cutoff M.H m, Pass M c x m t) ∧
            ∀ i : Label, i.1 ≤ x.cutoff → ∀ (d : BandSide) (P : Band),
              Band.Fits M K x i d τ P → Band.Exact b P := by
  obtain ⟨ε,c,b,hε,hc,hb,hb',hp⟩ := select_bands h
  obtain ⟨τ,hτ,ht⟩ := travel_accuracy h hb
  refine ⟨ε,τ,c,b,hε,hτ,hc,hb,hb',?_⟩
  intro base runs hcomp
  obtain ⟨n,hw,hn⟩ := hp base runs hcomp
  refine ⟨n,hw,?_⟩
  intro x hx he
  obtain ⟨hp',hl⟩ := hn x hx he
  refine ⟨hp',?_⟩
  intro i hi d P hf
  apply P.exact_of_lower hb hf.unit hf.positive
  by_cases hzero : size K x.cutoff i d = 0
  · rw [Band.normalized, hf.empty hzero, Clipping.block_zero, ContinuousLinearMap.adjoint_one]
    change 2*b ≤ ‖P.e‖
    linarith only [hb',hf.unit]
  obtain ⟨he',σ,A,hσ,hA,ha⟩ := hf.model hzero
  have herr := ht x.phase x.cutoff i d A ha
  rw [← hA] at herr
  exact (projected (hl i hi d) hσ hf.unit he' hzero herr).1

universe u

/-- The solution spaces may be unrelated across cutoffs and count lists.
For inadmissible counts one can use the empty type. -/
def observe (X : (ℕ → ℕ) → ℕ → Type u) (phase : ∀ n N, X n N → Phases)
    (n : ℕ → ℕ) (N : ℕ) (z : X n N) : Run := ⟨n, N, phase n N z⟩

def observations (X : (ℕ → ℕ) → ℕ → Type u) (phase : ∀ n N, X n N → Phases)
    (N₀ : ℕ) : Set Run :=
  {x | ∃ n N, N₀ ≤ N ∧ ∃ z : X n N, x = observe X phase n N z}

/-- Choose the threshold before constructing the family of clipped fixed
points. Nonemptiness for every permitted list and cutoff gives nonemptiness
on the selected list. Every solution on that list passes every surviving
test, and every fitted band on it satisfies the unmodified equations. -/
theorem select_family (h : M.FiniteTypes K) :
    ∃ ε τ c b : ℝ, 0 < ε ∧ 0 < τ ∧ 0 < c ∧ 0 < b ∧ b ≤ 1/4 ∧
      ∀ (base : ℕ → ℕ) (X : (ℕ → ℕ) → ℕ → Type u)
        (phase : ∀ n N, X n N → Phases) (N₀ : ℕ),
      (∀ n, Window K base n → ∀ N, N₀ ≤ N → Nonempty (X n N)) →
      Comparison M K base (observations X phase N₀) ε →
      ∃ n : ℕ → ℕ, Window K base n ∧
        ∀ N, N₀ ≤ N → Nonempty (X n N) ∧ ∀ z : X n N,
          (∀ m, ∀ t ∈ finiteTests K N M.H m, Pass M c (observe X phase n N z) m t) ∧
            ∀ i : Label, i.1 ≤ N → ∀ (d : BandSide) (P : Band),
              Band.Fits M K (observe X phase n N z) i d τ P → Band.Exact b P := by
  obtain ⟨ε,τ,c,b,hε,hτ,hc,hb,hb',hs⟩ := select_exact h
  refine ⟨ε,τ,c,b,hε,hτ,hc,hb,hb',?_⟩
  intro base X phase N₀ hex hcomp
  obtain ⟨n,hw,hn⟩ := hs base _ hcomp
  exact ⟨n, hw, fun N hN => ⟨hex n hw N hN, fun z => hn (observe X phase n N z)
    ⟨n, N, hN, z, rfl⟩ rfl⟩⟩

end Kirchhoff.Gevrey.Causal
