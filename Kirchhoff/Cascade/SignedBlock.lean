module

public import Kirchhoff.Cascade.MarkedPersistence

@[expose] public section

/-!
# Invariance of the period derivative under a sign lift

Negating all retained pairs leaves the positive omitted pair unchanged.
On the lifted orbit of a supported two-mode mark, every allowed sign of
the retained mode is obtained this way, since the other pairs vanish.
The derivative at the signed point is unchanged even on these other
pairs, as the two factors in the scalar conjugation cancel.
-/

noncomputable section

namespace Kirchhoff.Modal.Mark

open Set Filter Cascade
open scoped Topology

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {r : ι} {p : Params r} {ε : ℝ}

/-- Keep the positive omitted pair and multiply all retained pairs by ε. -/
def retainedSign (r : ι) (ε : ℝ) (l : ι) : ℝ := if l = r then 1 else ε

omit [Fintype ι] in
theorem retainedSign_sq (r : ι) (hε : ε ^ 2 = 1) (l : ι) :
    retainedSign r ε l ^ 2 = 1 := by
  unfold retainedSign
  split <;> simp [hε]

omit [Fintype ι] in
theorem retainedSign_params (p : Params r) (ε : ℝ) :
    signedParams r (retainedSign r ε) p = (p.1, ε • p.2) := by
  refine Prod.ext rfl ?_
  funext j
  change retainedSign r ε j.val • p.2 j = ε • p.2 j
  rw [retainedSign, ite_eq_right j.property]

namespace Branch

variable (b c : Branch r r)


theorem scalar_time_map (hp : p ∈ b.source) (hε : ε ^ 2 = 1)
    (hc : (p.1, ε • p.2) ∈ c.source) (ht : b.time p ∈ c.window) :
    c.time (p.1, ε • p.2) = b.time p ∧ c.map (p.1, ε • p.2) = ε • b.map p := by
  have ha := arc_signedParams (b.valid hp) (retainedSign_sq r hε)
    (show retainedSign r ε r = 1 by simp [retainedSign]) (b.time p)
  rw [retainedSign_params] at ha
  have he : c.time (p.1, ε • p.2) = b.time p := by
    apply (c.unique _ hc _ ht).mp
    change (arc (p.1, ε • p.2) (b.time p)).1 r = 0
    rw [ha]
    exact mul_eq_zero_of_right _ (b.height_zero hp)
  refine ⟨he, ?_⟩
  rw [map, hit, he, ha]
  funext j
  simp only [read, reflectPairs, retainedSign, ite_eq_right j.property]
  rfl

theorem scalar_flight (hp : p ∈ b.source) (hε : ε ^ 2 = 1)
    (hc : (p.1, ε • p.2) ∈ c.source) (ht : b.time p ∈ c.window) :
    ∀ᶠ q in 𝓝 p.2, c.flight p.1 (ε • q) = ε • b.flight p.1 q := by
  have h₁ : Tendsto (fun q => (p.1, q)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have h₂ : Tendsto (fun q => (p.1, ε • q)) (𝓝 p.2) (𝓝 (p.1, ε • p.2)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.const_smul ε)
  filter_upwards [h₁.eventually (b.isOpen_source.mem_nhds hp),
    h₂.eventually (c.isOpen_source.mem_nhds hc),
    ((b.contDiffAt_time hp).continuousAt.tendsto.comp h₁).eventually
      (c.isOpen_window.mem_nhds ht)] with q hq hq' hqt
  exact (b.scalar_time_map c hq hε hq' hqt).2


/-- The same matrix appears on both sign lifts of a two-mode mark.
The receiving and sending sections use the same frame of retained pairs. -/
theorem fderiv_scalar_flight (hp : p ∈ b.source) (hε : ε ^ 2 = 1)
    (hc : (p.1, ε • p.2) ∈ c.source) (ht : b.time p ∈ c.window) :
    fderiv ℝ (c.flight p.1) (ε • p.2) = fderiv ℝ (b.flight p.1) p.2 := by
  let R := ε • ContinuousLinearMap.id ℝ (Coords r)
  have h₁ := ((c.contDiffAt_flight hc).differentiableAt (by simp)).hasFDerivAt.comp
    p.2 R.hasFDerivAt
  have h₂ := R.hasFDerivAt.comp p.2
    ((b.contDiffAt_flight hp).differentiableAt (by simp)).hasFDerivAt
  have hu := h₁.unique (h₂.congr_of_eventuallyEq (b.scalar_flight c hp hε hc ht))
  apply ContinuousLinearMap.ext
  intro x
  have he : fderiv ℝ (c.flight p.1) (ε • p.2) (ε • x) =
      ε • fderiv ℝ (b.flight p.1) p.2 x := DFunLike.congr_fun hu x
  rw [map_smul] at he
  simpa only [smul_smul, ← sq, hε, one_smul] using congrArg (fun y => ε • y) he

variable [Fintype κ] [DecidableEq κ] (j : ι ↪ κ) {a : ℝ} {H : κ → ℝ}
  (d : Branch (j r) (j r))

/-- Use the supported branch even when the actual ambient return was
chosen independently through the opposite lift. -/
theorem fderiv_signed_modalBlock (hp : p ∈ b.source)
    (hh : ∀ t, H (j t) = a * p.1.2 t) (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hd : ((p.1.1,H), ε • includeCoords j r p.2) ∈ d.source)
    (ht : b.time p / a ∈ d.window) (i : {i // i ≠ r}) (hi : ∀ l : {l // l ≠ r}, l = i)
    (x : Coords (j r)) (l : {l // l ≠ j r}) :
    fderiv ℝ (d.flight (p.1.1,H)) (ε • includeCoords j r p.2) x l =
      b.modalBlock j p H a i l (x l) := by
  obtain ⟨c,hc,htc,_⟩ := b.exists_extension j hp hh ha
    (show Set.univ ∈ 𝓝 (b.time p / a) from univ_mem)
  have he := c.fderiv_scalar_flight d hc hε hd (htc ▸ ht)
  exact (congrFun (DFunLike.congr_fun he x) l).trans
    (b.fderiv_flight_modalBlock j c hp hh ha.ne' hc (htc ▸ c.time_mem _ hc) i hi x l)

namespace Family

variable {b} (f : b.Family) {u : Settings κ}

theorem fderiv_signed_familyBlock (ha : 0 < a) (hs : activeSettings j a u ∈ f.base)
    (hε : ε ^ 2 = 1) (hd : (u, ε • f.extendedPoint j a u) ∈ d.source)
    (ht : b.time (f.supportedParams j (a,u)) / a ∈ d.window)
    (i : {i // i ≠ r}) (hi : ∀ l : {l // l ≠ r}, l = i)
    (x : Coords (j r)) (l : {l // l ≠ j r}) :
    fderiv ℝ (d.flight u) (ε • f.extendedPoint j a u) x l =
      f.familyBlock j i (a,u) l (x l) := by
  have hh : ∀ t, u.2 (j t) = a * (activeSettings j a u).2 t :=
    fun t => (mul_div_cancel₀ _ ha.ne').symm
  exact b.fderiv_signed_modalBlock j d (f.source hs) hh ha hε hd ht i hi x l

end Family
end Branch
end Kirchhoff.Modal.Mark
