module

public import Kirchhoff.Cascade.SharedBranch
public import Kirchhoff.Dynamics.MarkSymplectic
public import Kirchhoff.Dynamics.Hyperbolic

@[expose] public section

/-!
# Physical two-dimensional blocks at a marked period

A two-mode motion has one free pair in the positive section chart.
After any extension by zero, one free pair is still governed by the
same internal return derivative. Every other pair is governed by its
own passive period map in the original phase coordinates.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Kirchhoff.Hyperbolic

/-- Strict hyperbolicity of the physical trace follows directly from
the unstable eigenvector and the characteristic identity. -/
theorem Area.trace_of_saddle {M : Plane → Plane} (ha : Area M) (hs : Saddle M) :
    2 < |tr M| := by
  obtain ⟨s,u,_,b,hw,_,_,hb,_,hu⟩ := hs
  have hc := ha.cayley u
  rw [hu, ha.smul, hu, smul_smul, smul_smul] at hc
  have hd := congrArg (wedge s) hc
  rw [wedge_smul_right, wedge_sub_right, wedge_smul_right, hw, mul_one, mul_one] at hd
  have he : tr M * b = b^2 + 1 := by nlinarith
  apply lt_of_mul_lt_mul_right _ (abs_nonneg b)
  rw [← abs_mul, he, abs_of_pos (by positivity : (0:ℝ) < b^2+1)]
  nlinarith [sq_abs b, sq_pos_of_pos (sub_pos.mpr hb)]

end Kirchhoff.Hyperbolic

namespace Kirchhoff.Modal

open Hyperbolic Cascade

variable {ι κ : Type*} [Fintype ι]

theorem passiveTransfer_area (β : ℝ) (h : ι → ℝ) (z : State ι) (ρ t : ℝ) :
    Area (passiveTransfer β h z ρ t) := by
  intro x y
  simpa only [wedge, passiveTransfer_apply, Passive.det, passiveColumn_zero] using
    Passive.det_constant (passiveColumn_solves β h z ρ x 0 t)
      (passiveColumn_solves β h z ρ y 0 t)

theorem passiveTransfer_trace (β : ℝ) (h : ι → ℝ) (z : State ι) (ρ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    tr (passiveTransfer β h z ρ t) = Hill.trace (Hill.profile β h z) t ρ := by
  rw [Hill.column_trace (Hill.profile_continuous β h z).continuousOn ht]
  simp only [tr, e₁, e₂, passiveTransfer_apply, fun p => Hill.passiveColumn_eq β h z ρ p ht]

namespace Mark.Branch

variable [DecidableEq ι] {r : ι} (b : Branch r r) {p : Params r}

/-- Read the derivative in the one independent pair of a two-mode motion. -/
def internalBlock (p : Params r) (i : {i // i ≠ r}) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.proj i : Coords r →L[ℝ] Plane).comp
    ((fderiv ℝ (b.flight p.1) p.2).comp
      (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ Plane))

theorem internalBlock_apply (p : Params r) (i : {i // i ≠ r}) (x : Plane) :
    b.internalBlock p i x = fderiv ℝ (b.flight p.1) p.2 (fun _ => x) i := rfl

theorem internalBlock_eval (p : Params r) (i : {i // i ≠ r})
    (hi : ∀ l : {l // l ≠ r}, l = i) (x : Coords r) :
    b.internalBlock p i (x i) = fderiv ℝ (b.flight p.1) p.2 x i := by
  rw [internalBlock_apply, show (fun _ : {l // l ≠ r} => x i) = x from
    funext fun l => congrArg x (hi l).symm]

private theorem coordForm_unique (h : ι → ℝ) (i : {i // i ≠ r})
    (hi : ∀ l : {l // l ≠ r}, l = i) (x y : Coords r) :
    coordForm h r x y = wedge (x i) (y i) / h i := by
  rw [coordForm_apply, Finset.sum_eq_single i]
  · rfl
  · exact fun l _ hl => (hl (hi l)).elim
  · simp

/-- Symplecticity in the true energy section gives determinant one in
the unscaled independent pair. -/
theorem internalBlock_area (hp : p ∈ b.source) (hh : ∀ l, p.1.2 l ≠ 0)
    (i : {i // i ≠ r}) (hi : ∀ l : {l // l ≠ r}, l = i) :
    Area (b.internalBlock p i) := by
  intro x y
  have he := b.coordForm_flight hp hh (fun _ => x) (fun _ => y)
  rw [coordForm_unique _ i hi, coordForm_unique _ i hi] at he
  exact (div_left_inj₀ (hh i)).mp he

variable [Fintype κ] [DecidableEq κ] (j : ι ↪ κ)
  {a : ℝ} {H : κ → ℝ}

/-- The block at a chosen label uses the original pair coordinates.
It is independent of the dimensions of the two incident systems. -/
def modalBlock (p : Params r) (H : κ → ℝ) (a : ℝ)
    (i : {i // i ≠ r}) (l : {l // l ≠ j r}) : Plane →L[ℝ] Plane :=
  if l = unmarkedEmbedding j r i then b.internalBlock p i
  else passiveTransfer p.1.1.1 p.1.2 (start p) (H l.val / a) (b.time p)

omit [Fintype κ] in
@[simp] theorem modalBlock_internal (p : Params r) (H : κ → ℝ) (a : ℝ)
    (i : {i // i ≠ r}) :
    b.modalBlock j p H a i (unmarkedEmbedding j r i) = b.internalBlock p i :=
  ite_eq_left rfl

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private theorem outside_of_ne (i : {i // i ≠ r}) (hi : ∀ l : {l // l ≠ r}, l = i)
    (l : {l // l ≠ j r}) (hl : l ≠ unmarkedEmbedding j r i) :
    l.val ∉ range j := by
  rintro ⟨s,hs⟩
  have hn : s ≠ r := fun h => l.property (hs.symm.trans (congrArg j h))
  have he : l = unmarkedEmbedding j r ⟨s, hn⟩ := Subtype.ext hs.symm
  exact hl (he.trans (congrArg (unmarkedEmbedding j r) (hi _)))

variable (c : Branch (j r) (j r))

/-- The actual marked differential is diagonal by modal pairs. The
single internal slot retains the supported differential, including its
own time correction. -/
theorem fderiv_flight_modalBlock (hp : p ∈ b.source)
    (hh : ∀ s, H (j s) = a * p.1.2 s) (ha : a ≠ 0)
    (hc : extendParams j H p ∈ c.source) (ht : b.time p / a ∈ c.window)
    (i : {i // i ≠ r}) (hi : ∀ l : {l // l ≠ r}, l = i)
    (x : Coords (j r)) (l : {l // l ≠ j r}) :
    fderiv ℝ (c.flight (p.1.1,H)) (includeCoords j r p.2) x l =
      b.modalBlock j p H a i l (x l) := by
  by_cases hl : l = unmarkedEmbedding j r i
  · subst l
    have hn (w : {w // w ∉ range j}) : unmarkedEmbedding j r i ≠ outer j r w :=
      fun he => w.property ⟨i, congrArg Subtype.val he⟩
    rw [b.fderiv_flight_split j c hp hh ha hc ht, Pi.add_apply, Finset.sum_apply,
      Finset.sum_eq_zero (fun w _ => Pi.single_eq_of_ne (hn w) _), add_zero,
      includeCoords_eval, modalBlock_internal]
    exact (b.internalBlock_eval p i hi (restrictCoords j r x)).symm
  · rw [modalBlock, ite_eq_right hl]
    exact b.fderiv_flight_external j c hp hh ha hc ht (outside_of_ne j i hi l hl) x

omit [Fintype κ] in
theorem modalBlock_area (hp : p ∈ b.source) (hh : ∀ l, p.1.2 l ≠ 0)
    (H : κ → ℝ) (a : ℝ) (i : {i // i ≠ r}) (hi : ∀ l : {l // l ≠ r}, l = i)
    (l : {l // l ≠ j r}) :
    Area (b.modalBlock j p H a i l) := by
  unfold modalBlock
  split
  · exact b.internalBlock_area hp hh i hi
  · exact passiveTransfer_area _ _ _ _ _

omit [Fintype κ] in
theorem modalBlock_det (hp : p ∈ b.source) (hh : ∀ l, p.1.2 l ≠ 0)
    (H : κ → ℝ) (a : ℝ) (i : {i // i ≠ r}) (hi : ∀ l : {l // l ≠ r}, l = i)
    (l : {l // l ≠ j r}) :
    let U := b.modalBlock j p H a i l
    (U (1,0)).1 * (U (0,1)).2 - (U (1,0)).2 * (U (0,1)).1 = 1 :=
  (b.modalBlock_area j hp hh H a i hi l e₁ e₂).trans wedge_basis

omit [Fintype κ] in
/-- The pair on each participating label has a stable and an unstable
line. For an external label, the trace is evaluated in the time unit
of the supported orbit. -/
theorem modalBlock_hyperbolic (hp : p ∈ b.source) (hh : ∀ l, p.1.2 l ≠ 0)
    (i : {i // i ≠ r}) (hi : ∀ l : {l // l ≠ r}, l = i)
    (hs : Saddle (b.internalBlock p i)) (hT : 0 ≤ b.time p)
    (hout : ∀ l ∉ range j, 2 < |Hill.trace
      (Hill.profile p.1.1.1 p.1.2 (start p)) (b.time p) (H l / a)|)
    (l : {l // l ≠ j r}) :
    Area (b.modalBlock j p H a i l) ∧ 2 < |tr (b.modalBlock j p H a i l)| := by
  refine ⟨b.modalBlock_area j hp hh H a i hi l, ?_⟩
  unfold modalBlock
  split
  · exact (b.internalBlock_area hp hh i hi).trace_of_saddle hs
  · rename_i hl
    rw [passiveTransfer_trace _ _ _ _ hT]
    exact hout l.val (outside_of_ne j i hi l hl)

omit [Fintype κ] in
theorem modalBlock_saddle (hp : p ∈ b.source) (hh : ∀ l, p.1.2 l ≠ 0)
    (i : {i // i ≠ r}) (hi : ∀ l : {l // l ≠ r}, l = i)
    (hs : Saddle (b.internalBlock p i)) (hT : 0 ≤ b.time p)
    (hout : ∀ l ∉ range j, 2 < |Hill.trace
      (Hill.profile p.1.1.1 p.1.2 (start p)) (b.time p) (H l / a)|)
    (l : {l // l ≠ j r}) :
    Saddle (b.modalBlock j p H a i l) := by
  obtain ⟨ha,ht⟩ := b.modalBlock_hyperbolic j hp hh i hi hs hT hout l
  exact ha.saddle_of_trace ht

/-- The internal block varies continuously in the point, frequencies,
constant coefficient and energy. -/
theorem continuousAt_internalBlock (hp : p ∈ b.source) (i : {i // i ≠ r}) :
    ContinuousAt (fun y => b.internalBlock y i) p := by
  have hf : ContinuousAt (fun y : Params r => fderiv ℝ (b.flight y.1) y.2) p := by
    let R := ContinuousLinearMap.inr ℝ ((ℝ × ℝ) × (ι → ℝ)) (Coords r)
    have hd := ((b.contDiffAt_map hp).continuousAt_fderiv (by simp)).clm_comp
      (continuousAt_const (y := R))
    apply hd.congr
    filter_upwards [b.isOpen_source.mem_nhds hp] with y hy
    exact ContinuousLinearMap.ext fun v => (b.fderiv_flight hy v).symm
  exact continuousAt_const.clm_comp (hf.clm_comp continuousAt_const)

end Mark.Branch

end Kirchhoff.Modal
