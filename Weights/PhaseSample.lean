module

public import Weights.PhaseScale
public import Weights.FactorsMargins
public import Kirchhoff.Gevrey.MovingProduct

@[expose] public section

/-!
# Moving period products for arbitrary half-stay samples

The auxiliary index can include the entire orbit, the stage, a label
and the proposed count. The limits on the data are uniform in this
index. They do not compare the accumulated angle with a constant
multiple of the period angle.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Cascade.PassiveRoute
open Gevrey.MovingProduct Filter Finset
open scoped Topology Classical

/-- A sample begins at s in chronological coordinates. Outgoing returns
are indexed backwards, starting at the flight. -/
def sample (d : HalfStay.Data) (U : ℕ → Op) (s n : ℕ) : Half :=
  ⟨n, if d.out then reverseOp U (s+n) else shift U s, U (s+n)⟩

variable {ι : Type*} {l : Filter ι} {r : HalfStay.Route} {K : ℕ}
    {i : ι → Label} {j s n m : ι → ℕ} {U : ι → ℕ → Op}
    {ε : ℝ} {d : HalfStay.Data}

/-- Tails are measured at a fixed depth D before passing to the physical
limit. The count, the nominal data and the observations may all vary. -/
structure Samples (l : Filter ι) (r : HalfStay.Route) (K : ℕ)
    (i : ι → Label) (j s n : ι → ℕ) (U : ι → ℕ → Op) : Prop where
  mem : ∀ x, j x / 2 ∈ bands K (i x)
  count : Tendsto n l atTop
  det : ∀ᶠ x in l, ∀ k < n x, ((sample (r.data (i x) (j x)) (U x) (s x) (n x)).A k).det = 1
  close : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, ∀ k < n x,
    ‖(sample (r.data (i x) (j x)) (U x) (s x) (n x)).A k - r.A (i x) (j x) k‖ ≤ ε
  flight : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, j x % 2 = 0 →
    ‖U x (s x+n x) - r.flight (i x) (j x/2)‖ ≤ ε
  tv : Tendsto (fun z : ℕ × ι => variation
    (sample (r.data (i z.2) (j z.2)) (U z.2) (s z.2) (n z.2)).A z.1 (n z.2 - z.1))
    (deep l) (𝓝 0)

namespace Samples

def atData (l : Filter ι) (r : HalfStay.Route) (i : ι → Label) (j : ι → ℕ)
    (d : HalfStay.Data) := l ⊓ 𝓟 {x | r.data (i x) (j x) = d}

theorem same (l : Filter ι) (r : HalfStay.Route) (i : ι → Label) (j : ι → ℕ)
    (d : HalfStay.Data) :
    ∀ᶠ x in atData l r i j d, r.data (i x) (j x) = d :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

theorem assemble (h : Samples l r K i j s n U) (hr : Prepared r K)
    {P : ι → Prop} (all : ∀ d ∈ r.recorded K, ∀ᶠ x in atData l r i j d, P x) :
    ∀ᶠ x in l, P x := by
  have h₁ : ∀ᶠ x in l, ∀ d ∈ r.recorded K, r.data (i x) (j x) = d → P x :=
    (eventually_all_finite hr.finite).mpr (fun d hd => eventually_inf_principal.mp (all d hd))
  filter_upwards [h₁] with x hx
  exact hx _ ⟨i x,j x,h.mem x,rfl⟩ rfl

theorem family (h : Samples l r K i j s n U) (hr : Prepared r K) (hd : d ∈ r.recorded K) :
    Family (atData l r i j d) d
      (fun x => sample (r.data (i x) (j x)) (U x) (s x) (n x)) := by
  have hl : atData l r i j d ≤ l := inf_le_left
  refine ⟨hr.returns.mem hd,h.count.mono_left hl,h.det.filter_mono hl,?_,?_,?_⟩
  · intro ε hε
    filter_upwards [(h.close ε hε).filter_mono hl,same l r i j d] with x hx he
    rw [← he]
    exact hx
  · intro ho
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(h.flight _ (half_pos hε)).filter_mono hl,same l r i j d] with x hx he
    rw [dist_eq_norm,← he]
    rw [← he] at ho
    exact (hx ho).trans_lt (half_lt_self hε)
  · refine h.tv.mono_left ?_
    intro t ht
    exact eventually_curry_iff.mpr ((eventually_curry_iff.mp ht).mono
      fun _ h' => h'.filter_mono hl)

theorem approx (h : Samples l r K i j s n U) (hr : Prepared r K) (hε : 0 < ε) :
    ∀ᶠ x in l,
      let d := r.data (i x) (j x)
      let a := sample d (U x) (s x) (n x)
      ‖a.signed d - model d (a.phase d)‖ ≤ ε := by
  apply h.assemble hr
  intro d hd
  filter_upwards [same l r i j d, (h.family hr hd).limit.norm.eventually
    (ge_mem_nhds (show ‖(0 : Op)‖ < ε by simpa using hε))] with x he hx
  rw [← he] at hx
  exact hx

theorem elliptic (h : Samples l r K i j s n U) (hr : Prepared r K) :
    ∀ᶠ x in l,
      let d := r.data (i x) (j x)
      ¬d.hyper → ∀ k, (sample d (U x) (s x) (n x)).b d k = 1 := by
  apply h.assemble hr
  intro d hd
  by_cases hh : d.hyper
  · filter_upwards [same l r i j d] with x hx
    rw [hx]
    exact fun he => (he hh).elim
  have hv := hr.returns.mem hd
  obtain ⟨δ,C,hc⟩ := Gevrey.MovingSpectrum.elliptic_box
    (show |Elliptic.tr d.target| < 2 by rw [hv.target_trace]; exact (hv.elliptic hh).elliptic)
  filter_upwards [same l r i j d,(h.family hr hd).closeW hc.radius] with x hx hu
  rw [← hx] at hu hc
  exact fun _ k => hc.divisor (hu k)

theorem outgoing (h : Samples l r K i (fun x => 2*m x) s n U)
    (hr : Prepared r K) (hell : ∀ x, ¬r.H (i x) (m x)) (hε : 0 < ε) :
    ∀ᶠ x in l,
      let d := r.data (i x) (2*m x)
      ‖r.model.D (i x) (2*m x) * Elliptic.turn (Elliptic.J (r.U (i x) (m x)))
        ((sample d (U x) (s x) (n x)).phase d) - segment (U x) (s x) (n x+1)‖ ≤ ε := by
  filter_upwards [h.elliptic hr,h.approx hr hε] with x he ha
  let d := r.data (i x) (2*m x)
  let a := sample d (U x) (s x) (n x)
  have ho : d.out := show 2*m x % 2 = 0 by omega
  have hu : d.U = r.U (i x) (m x) := by
    change r.U (i x) (halfMark (2*m x)) = _
    rw [show halfMark (2*m x) = m x by unfold halfMark; omega]
  have hh : ¬d.hyper := by
    rw [HalfStay.Data.hyper,hu]
    exact hell _
  have hf : a.factors d = reverseOp (U x) (s x+n x) := by
    funext k
    change (a.b d k)⁻¹ • a.A k = _
    rw [he hh,inv_one,one_smul]
    change (if d.out then reverseOp (U x) (s x+n x) else shift (U x) (s x)) k = _
    rw [ite_eq_left ho]
  have hs : a.signed d = segment (U x) (s x) (n x+1) := by
    rw [Half.signed,ite_eq_left ho,hf,backwards]
    change U x (s x+n x) * adjugate (segment _ 0 (n x)) = _
    rw [segment_reverse _ (by omega),adjugate_adjugate,
      show s x+n x-(0+n x) = s x by omega,segment_succ]
  change ‖a.signed d - model d (a.phase d)‖ ≤ ε at ha
  rw [hs,model,ite_eq_right hh,ite_eq_left ho,hu,norm_sub_rev] at ha
  exact ha

end Samples
end Kirchhoff.Weights.Phase
