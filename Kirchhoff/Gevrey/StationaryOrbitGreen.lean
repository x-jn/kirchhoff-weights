module

public import Kirchhoff.Gevrey.StationaryOrbitLocal

@[expose] public section

/-!
# Uniform hyperbolicity for the true internal derivative

The finite list of frames has a single operator norm bound in both
directions. Its spectral gap is taken from the diagonalization of the
limiting derivatives.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Stationary

open Cascade Cascade.Trial Cascade.UniformInverse Cascade.Directions Cascade.MarkedFrames Real
open Cascade.EdgeTypes (kind I)

variable {J : Type*} [Fintype J] {μ : ℝ}

theorem restrict_split {A : Operator J} {F : J → Pair ≃L[ℝ] Pair}
    (hm : 0 < μ) (hd : ∃ u s, Profile.Gap μ u s ∧ ∀ x,
      A (Wiring.block F x) = Wiring.block F (Profile.diagonal u s x)) (j : J) :
    Splitting (restrict A j) (F j) (exp (-μ)) := by
  obtain ⟨u,s,hg,he⟩ := hd
  obtain ⟨hu,hs⟩ := hg j
  refine ⟨u j,s j,(one_le_exp_iff.mpr hm.le).trans hu,?_,hs,?_⟩
  · rw [abs_inv, exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (exp_pos _) hu
  · intro z
    change A (fun _ => F j z) j = _
    rw [slot_formula he]
    simp only [ContinuousLinearEquiv.symm_apply_apply]

variable {B : Box} {K : ℕ} {p : Pattern B K}

/-- A fixed positive tolerance works simultaneously for all trial
nodes on every truncation, at every choice of counts. -/
theorem uniform_period (p : Pattern B K) :
    ∃ θ G : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 1 ≤ G ∧ ∀ (o : Orbit p) (s : Node o.N o.w),
      Green (period o s) B.α θ G := by
  obtain ⟨L,hL,hP,hQ⟩ := Wiring.finite_frame_bound (frames p.P) (frames p.Q)
  have hgap : exp (-B.μ) < exp (-B.α) := exp_lt_exp.mpr (neg_lt_neg B.hαμ)
  have ht : 0 < (exp (-B.α)-exp (-B.μ))/4/L/L := by
    have := zero_lt_one.trans_le hL
    have := sub_pos.mpr hgap
    positivity
  let G := L * (4*L/(exp (-B.α)-exp (-B.μ)))
  let θ := (exp (-B.α)-exp (-B.μ))/4/L/L
  have hall (o : Orbit p) (s : Node o.N o.w) : Green (period o s) B.α θ G := by
    let k := kind p.p p.tag s.1
    unfold period
    split
    · exact (restrict_split B.hμ (p.leftJac_diagonal k) (I k)).green B.hα
        (exp_pos _).le hgap hL (fun z => (hP k (I k) z).1) (fun z => (hP k (I k) z).2)
    · exact (restrict_split B.hμ (p.rightJac_diagonal k) (I k)).green B.hα
        (exp_pos _).le hgap hL (fun z => (hQ k (I k) z).1) (fun z => (hQ k (I k) z).2)
  exact ⟨min θ 1,max G 1,lt_min ht one_pos,min_le_right _ _,le_max_right _ _,
    fun o s => (hall o s).weaken B.hα (lt_min ht one_pos) le_rfl
      (min_le_left _ _) (le_max_left _ _)⟩


/-- A whole chronological half uses the same actual period. -/
theorem period_at (o : Orbit p) (e : Fin (4*o.N)) (out : Bool) (i : ℕ) :
    period o (atNode o.w e out i) = period o (atNode o.w e out 0) := by
  have h (j : ℕ) :
      index (atNode o.w e out j) ≤ o.w (edge (atNode o.w e out j)) ↔ out = true := by
    cases out <;> simp [atNode]; omega
  unfold period
  by_cases he : out = true
  · rw [ite_eq_left ((h i).mpr he), ite_eq_left ((h 0).mpr he)]
    rfl
  · rw [ite_eq_right (mt (h i).mp he), ite_eq_right (mt (h 0).mp he)]
    rfl

end Kirchhoff.Gevrey.Stationary
