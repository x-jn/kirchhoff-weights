module

public import Damping.PowersReductions
public import Damping.Sparse
public import Damping.FrictionGraph

@[expose] public section

/-!
# A necessary integral condition for the proposed string examples

The positive theorem is used in its own solution space. In particular the
contradiction applies to a global graph-continuous solution, without a claim
about weaker continuations.
-/

noncomputable section

open Set MeasureTheory

namespace Damping.String

variable {γ φ : ℝ → ℝ} {u₀ v₀ : ℕ → ℝ} {u v : ℝ → ℕ → ℝ} {T : ℝ}

theorem AllWeights.implications (hw : AllWeights φ u₀ v₀) (hφ : Weight φ) :
    Local.InDomain Measure.count (fun n : ℕ => (n : ℝ)) u₀ v₀ ∧
      ∀ r > (0 : ℝ), HasData Measure.count (fun n : ℕ => (n : ℝ))
        (fun x => r * φ x) u₀ v₀ := by
  have hsm := Sparse.smooth_of_data hφ.2 hw
  refine ⟨Powers.smooth_graph (fun q hq => (hsm q hq.le).1)
    (fun q hq => (hsm q hq.le).2), ?_⟩
  intro r hr
  unfold HasData
  apply Integrable.integrableOn
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow]
  exact integrable_count_iff.mpr (Sparse.classa_of_data hw r hr).norm

theorem Solves.no_unique_global (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (hb : Blowup T u v) :
    ¬ GloballySolvable Measure.count (fun n : ℕ => (n : ℝ))
      (fun n : ℕ => γ n) (fun s => 1+s) u₀ v₀ := by
  rintro ⟨w,z,hg,hu⟩
  apply Friction.cannot_match hb (mem_Ici.mpr hb.1.le) Ico_subset_Ici_self hg
  have he := Measure.ae_count_iff.mp (hu _ ordConnected_Ico _ _ hs.2.2)
  intro t ht
  exact ⟨funext fun n => (he n t ht ht.1).1.symm,
    funext fun n => (he n t ht ht.1).2.symm⟩

/-- On this single datum, finite-time blow-up is incompatible with
the positive conclusion of the dichotomy. -/
theorem Solves.converges_of_positive (hs : Solves γ (Ico 0 T) u₀ v₀ u v)
    (hb : Blowup T u v) (hγ : RegularDamping γ) (hφ : Weight φ)
    (hw : AllWeights φ u₀ v₀)
    (hpos : PositiveCase Measure.count (fun n : ℕ => (n : ℝ)) γ φ
      (fun s => 1+s) u₀ v₀) :
    Converges γ φ := by
  by_contra hdiv
  have hd := hw.implications hφ
  exact hs.no_unique_global hb (hpos hγ hφ hdiv Powers.string_law
    (measurable_of_countable _) Nat.cast_nonneg hd.1 ⟨1, one_pos, hd.2 1 one_pos⟩)

end Damping.String
