module

public import Kirchhoff.Gevrey.ScaleTrace

@[expose] public section

/-!
# Terminal transport at the physical generation times

The finite approximation keeps the reverse transfer estimate on the
actual two-slot packet. The coordinate of the zero extension at each
generation boundary is the coordinate of the corresponding restored
state, including the last boundary of the truncation.

Adapted from Jianuo Xu, `Analysis/TrialApproximation` and
`Cascade/ZeroExtension`, 4b330a2d82b80b1d2d35148af923ff28271aed96
(CC BY 4.0), and the fixed-energy version in `Gevrey/FixedArcs`.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Cascade Trial Trial.ArcTable Gluing Set Filter
open NearWeights (envelope)
open Terminal (packet)

variable {N C K : ℕ} {w : ℕ → ℕ} {a r U η l u β E ξ : ℝ}
    {e : Label ↪ ℕ} {H : ℕ → ℝ} {A : ArcTable N w}

theorem extended_at (h : A.FixedFits e r a η H l u β E) (i : Mode N) {k : ℕ} (hk : k ≤ N) :
    let P := A.fixedPlan e r a
    let t := Duration.start (genDuration w P) k
    (ZeroExtension.X e β E P t (e i.val), ZeroExtension.V e β E P t (e i.val)) =
      Gluing.slot (P.state β E (Trial.offset w (4*k))) i := by
  let P := A.fixedPlan e r a
  have hstep : Trial.offset w (4*k) ≤ P.steps :=
    (offset_strictMono w).monotone (Nat.mul_le_mul_left 4 hk)
  dsimp only
  rw [genDuration_start w _ hk]
  change (ZeroExtension.X e β E P (P.time (Trial.offset w (4*k))) (Frequencies.finiteIndex e N i),
    ZeroExtension.V e β E P (P.time (Trial.offset w (4*k))) (Frequencies.finiteIndex e N i)) = _
  simp only [ZeroExtension.X, ZeroExtension.V, Frequencies.fill_apply,
    (P.assemble h.initial_margin h.matched hstep).2]
  rfl

theorem extended_far (h : A.FixedFits e r a η H l u β E)
    (hf : TraceFar A e r a β E H K ξ) {j n : ℕ} (hj : j+K+2 < N)
    (hn : n ∈ packet (Frequencies.slot e) j) :
    let P := A.fixedPlan e r a
    let t := Duration.start (genDuration w P)
    let z := fun t => (ZeroExtension.X e β E P t n, ZeroExtension.V e β E P t n)
    ∃ i : ℕ, (i = j ∨ i = j+1) ∧
      ‖z (t (j+K+2))‖ ≤ Real.exp (ξ * H i) * ‖z (t N)‖ := by
  obtain ⟨i, hi, rfl⟩ := (Frequencies.mem_packet_iff e).mp hn
  let v : Mode N := ⟨i, mem_allLabels.mpr (by omega)⟩
  refine ⟨i.1, hi, ?_⟩
  dsimp only
  rw [extended_at h v hj.le, extended_at h v le_rfl]
  exact hf j hj v hi

/-- This step is independent of the choice of a fourth-power clock. -/
theorem fixed_approximation_trace
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1) (ha : 1 < a) (hr : 0 < r)
    (hU : 0 < U) (hu : ∀ i, freq (e i) ≤ U * (r * a^i.1)) (hl : 0 < l) (hlu : l ≤ u)
    (hH : ∀ j, 0 < H j) (htime : Summable (fun j => H j * (a⁻¹)^j))
    (hs : FixedSmall η H a β U u)
    (hrapid : ∀ k : ℕ, Summable (fun n => freq n ^ k * envelope e H (amplification β U a u) η n))
    (hsmall : 2 * (∑' n, envelope e H (amplification β U a u) η n ^ 2) ≤ E / 2)
    (hfit : TraceFamily e r a η H C l u β E K ξ) :
    ∃ P : FixedTerminal.Approximation β E, P.slot = Frequencies.slot e ∧
      P.lo = fixedLower H a r l ∧ P.hi = fixedUpper H C a r u ∧
      P.A = envelope e H (amplification β U a u) η ∧ FiniteFar P H K ξ := by
  have hfit' : ∀ N, ∃ (w : ℕ → ℕ) (A : ArcTable N w),
      A.FixedFits e r a η H l u β E ∧ (0 < N → FixedWindow H C N w) ∧
      TraceFar A e r a β E H K ξ := by
    rintro (_ | N)
    · exact ⟨0, emptyFixed 0 η H, emptyFixed_fits hE.1,
        fun h => (Nat.lt_irrefl _ h).elim, fun j hj => by omega⟩
    · obtain ⟨w, hw, A, hA, hf⟩ := hfit (N+1) (Nat.succ_pos N)
      exact ⟨w, A, hA, fun _ => hw, hf⟩
  choose w A hA hw hf using hfit'
  let P := fun N => (A N).fixedPlan e r a
  let D := amplification β U a u
  have hD : 0 ≤ D := zero_le_one.trans (amplification_ge ..)
  have henv : ∀ n, 0 ≤ envelope e H D η n := FixedTerminal.nonneg_envelope hD
  refine ⟨{
    hβ := hβ
    hE := hE
    slot := Frequencies.slot e
    X := fun N => ZeroExtension.X e β E (P N)
    V := fun N => ZeroExtension.V e β E (P N)
    d := fun N => genDuration (w N) (P N)
    lo := fixedLower H a r l
    hi := fixedUpper H C a r u
    lo_pos := fixedLower_pos hH ha hr hl
    hi_sum := fixedUpper_summable ha htime C r u
    duration := fun N j hj => (hA N).generation_time
      (hw N (Nat.zero_le j |>.trans_lt hj)) hH ha hr hl hlu hj
    stopped := fun N _ hj => genDuration_zero _ _ hj
    support := fun N t _ hn => ZeroExtension.support e (P N) β E t hn
    dx := fun N => ZeroExtension.dx e (P N) β E (fun _ => rfl)
    dv := ?_
    energy := ?_
    A := envelope e H D η
    nonneg := henv
    rapid := hrapid
    small := hsmall
    passive := fun N _ hj _ ht _ hn => ZeroExtension.passive e (P N) β E henv
      ((hA N).generation_passive hβ hE ha hr hU hu hs hj ht) hn
    terminal := ?_
  }, rfl, rfl, rfl, rfl, ?_⟩
  · intro N t n
    have h := ZeroExtension.dv e (P N) β E (fun _ => rfl) t n
    rw [show (P N).B = 0 from fixedPlan_B .., sub_zero] at h
    exact h
  · intro N t
    rw [modalEnergy, ZeroExtension.strain_X, ZeroExtension.strain_V]
    exact (hA N).energy t
  · intro N n hn
    rw [genDuration_start (w N) (P N) le_rfl]
    exact ZeroExtension.terminal e (P N) ((A N).fixedPlan_last e r a) (hA N).initial_margin
      (hA N).matched ((hA N).terminal_cap U) hn
  · intro N j hj n hn
    exact extended_far (hA N) (hf N) hj hn

#print axioms extended_far
#print axioms fixed_approximation_trace

end Kirchhoff.Gevrey.Scale
