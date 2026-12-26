module

public import Kirchhoff.Cascade.CutMarks
public import Kirchhoff.Cascade.CutPersistence

@[expose] public section

/-!
# Continuation with the prescribed signed endpoints

An active connection is specified at the nominal frequencies, including
the two full marked returns. The continued orbit has exactly the prescribed
marked limits and periods on a neighborhood in its own active frequencies.
In particular, no new choice of phases depending on distant modes occurs.
-/

noncomputable section

namespace Kirchhoff.Cascade.Cut
open Modal Modal.Mark Factors MarkTemplates Set Filter BoundedContinuousFunction
open scoped Topology ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {pair : Bool → Fin 2 ↪ ι} {b : Cut (pair false 0) (pair true 0)}
    {a β E : ℝ} {r : Fin 4} {T : Key → ℝ} {y : Key → Pair} {v : Bool → Fin 2 → ℝ}
    {V : Set Key} {h₀ : ι → ℝ} {x₀ : ℤ →ᵇ Coords (pair false 0)}
    {l u : Coords (pair false 0)}

private theorem start_pos {i : ι} {p : Params i} (hp : p ∈ admissible i) :
    0 < (start p).2 i :=
  (lift_mem_section (show p.2 ∈ Modal.Mark.domain p.1.1.1 p.1.1.2 i from hp)).2.1

omit [Fintype ι] [DecidableEq ι] in
private theorem positive_orientation {d : Bool}
    (hsec : ∀ k ∈ V, y k ∈ sectionSet β E 0)
    (hk : key a d (edge r pair h₀) ∈ V)
    (hv : v d 0 ^ 2 = 1)
    (hp : 0 < (markedState a r pair y v d h₀).2 (pair d 0)) :
    v d 0 = 1 := by
  rcases sq_eq_one_iff.mp hv with h|h
  · exact h
  have hy := (hsec _ hk).2.1
  simp only [markedState, liftState_snd, signedState, reflectPairs, h, neg_one_mul] at hp
  exact False.elim ((neg_neg_of_pos hy).not_ge hp.le)

/-- The section orientation and the independent coordinates of each end
are determined by equality of the physical marked states. -/
theorem Nominal.mark_identities (hn : b.Nominal (params β E h₀) x₀ l u)
    (hV : ∀ d, V ∈ 𝓝 (key a d (edge r pair h₀)))
    (hsec : ∀ k ∈ V, y k ∈ sectionSet β E 0)
    (hv : ∀ d i, v d i ^ 2 = 1)
    (hl : start (params β E h₀,l) = markedState a r pair y v false h₀)
    (hu : start (b.target (params β E h₀,u)) = markedState a r pair y v true h₀) :
    l = markedLeft a r pair y v h₀ ∧ u = b.markedRight a r pair y v h₀ ∧
      ∀ d, v d 0 = 1 := by
  refine ⟨?_, ?_, fun d => positive_orientation hsec (mem_of_mem_nhds (hV d)) (hv d 0) ?_⟩
  · rw [markedLeft, ← hl, start, read_lift]
  · rw [markedRight, ← hu, start, read_lift, target, b.frame.apply_symm_apply]
  · cases d
    · rw [← hl]
      exact start_pos (b.left.valid hn.first.mem.1)
    · rw [← hu]
      exact start_pos (b.right.valid hn.last.mem.1)

/-- The nominal cut continues with the very same physical marks and
periods in an open neighborhood of the active frequencies. The central
orbit and the constants controlling its tails are retained. -/
theorem Nominal.persist_marks
    (hn : b.Nominal (params β E h₀) x₀ l u)
    (hV : ∀ d, V ∈ 𝓝 (key a d (edge r pair h₀)))
    (hy : ContinuousOn y V) (hT : ContinuousOn T V)
    (hsec : ∀ k ∈ V, y k ∈ sectionSet β E 0)
    (hret : ∀ k ∈ V, flow β k.2 (y k) (T k) = y k)
    (hv : ∀ d i, v d i ^ 2 = 1)
    (hl : start (params β E h₀,l) = markedState a r pair y v false h₀)
    (hu : start (b.target (params β E h₀,u)) = markedState a r pair y v true h₀)
    (hL : b.time 0 (params β E h₀,l) = markedTime a r pair T false h₀)
    (hR : b.time 2 (params β E h₀,u) = markedTime a r pair T true h₀) :
    ∃ (x : (ι → ℝ) → ℤ →ᵇ Coords (pair false 0)) (μ C K : ℝ) (W : Set (ι → ℝ)),
      0 < μ ∧ 0 ≤ C ∧ 0 < K ∧ x h₀ = x₀ ∧ ContDiffAt ℝ ∞ x h₀ ∧
      IsOpen W ∧ W ∈ 𝓝 h₀ ∧ ContinuousOn x W ∧
      (∀ h ∈ W, b.Continued μ C K (params β E h) (x h)
        (markedLeft a r pair y v h) (b.markedRight a r pair y v h)) ∧
      ∀ h ∈ W, let p := params β E h
               let l' := markedLeft a r pair y v h
               let u' := b.markedRight a r pair y v h
               start (p,l') = markedState a r pair y v false h ∧
               start (b.target (p,u')) = markedState a r pair y v true h ∧
               b.time 0 (p,l') = markedTime a r pair T false h ∧
               b.time 2 (p,u') = markedTime a r pair T true h := by
  obtain ⟨rfl, rfl, hf⟩ := hn.mark_identities hV hsec hv hl hu
  obtain ⟨hlc, huc, hmarks⟩ :=
    b.prescribed_marks hV hy hT hsec hret hv hf hn.first hn.last hL hR
  obtain ⟨x, μ, C, K, hμ, hC, hK, hx, hdx, he⟩ :=
    hn.persist hlc huc (hmarks.mono fun _ h => h.1) (hmarks.mono fun _ h => h.2.1)
  obtain ⟨W, hW, ho, hw₀⟩ := mem_nhds_iff.mp (he.and hmarks)
  refine ⟨x, μ, C, K, W, hμ, hC, hK, hx, hdx, ho, ho.mem_nhds hw₀,
    fun _ h => (hW h).1.1.continuousWithinAt, fun _ h => (hW h).1.2, ?_⟩
  intro h hh
  obtain ⟨_, _, hτ, hτ', hst, hst'⟩ := (hW hh).2
  exact ⟨hst, hst', hτ, hτ'⟩

end Kirchhoff.Cascade.Cut
