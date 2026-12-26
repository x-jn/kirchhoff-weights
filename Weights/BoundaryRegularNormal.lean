module

public import Weights.BoundaryRegularTrace
public import Weights.BoundaryRegularMultiplier

/-!
# The normal derivative bootstrap

For a family of local graph translations, smooth L² parameter dependence
of the values and first spatial derivatives suffices at every level of
the Laplacian tower. We recover *all* higher derivatives in L², without
differentiating any boundary condition.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.BoundaryJet

open Set MeasureTheory Filter
open scoped ContDiff Topology

variable {d : ℕ} {Ω U P : Set (Space d)} {J : Set ℝ}
  {Φ : Space d → Space d → Space d} {b : Fin d → Space d → Space d → ℝ}

private theorem hessian_plot (hU : IsOpen U) (hbU : Bornology.IsBounded U)
    (hP : IsOpen P) (n : Fin d)
    (hb : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (b i)) (P ×ˢ univ))
    (hn : ∀ p ∈ P, ∀ x, b n p x = -1)
    {A : Fin d → Fin d → ℝ × Space d → Space d → ℝ}
    {f : ℝ × Space d → Space d → ℝ}
    (hs : ∀ z ∈ J ×ˢ P, ∀ x ∈ U, ∀ i j, A i j z x = A j i z x)
    (ht : ∀ z ∈ J ×ˢ P, ∀ x ∈ U, -(∑ i, A i i z x) = f z x)
    (hg : ∀ i j, L2Plot U (J ×ˢ P) (fun z x => A i j z x + b i z.2 x * A n j z x))
    (hf : L2Plot U (J ×ˢ P) f) (i j : Fin d) : L2Plot U (J ×ˢ P) (A i j) := by
  let G (i j : Fin d) (z : ℝ × Space d) (x : Space d) :=
    A i j z x + b i z.2 x * A n j z x
  let R (i j : Fin d) (z : ℝ × Space d) (x : Space d) :=
    G i j z x - b i z.2 x * G j n z x
  have hR (i j : Fin d) : L2Plot U (J ×ˢ P) (R i j) :=
    (hg i j).sub ((hg j n).mul_snd hU hbU hP (hb i))
  let c (p x : Space d) := (∑ k, b k p x ^ 2)⁻¹
  have hc : ContDiffOn ℝ ∞ (Function.uncurry c) (P ×ˢ univ) := by
    have hsum : ContDiffOn ℝ ∞ (fun z => ∑ k, b k z.1 z.2 ^ 2) (P ×ˢ (univ : Set (Space d))) :=
      ContDiffOn.sum fun k _ => (hb k).pow 2
    exact hsum.inv fun z hz =>
      (trace_coefficient_pos n (b := fun k => b k z.1 z.2) (hn z.1 hz.1 z.2)).ne'
  have hN := (hf.neg.sub (L2Plot.sum fun k => hR k k)).mul_snd hU hbU hP hc
  refine ((hR i j).add
    ((hN.mul_snd hU hbU hP (hb j)).mul_snd hU hbU hP (hb i))).congrOn hU ?_
  intro z hz x hx
  exact (hessian_from_trace n (b := fun k => b k z.2 x)
    (H := fun k l => A k l z x) (G := fun k l => G k l z x)
    (hn z.2 hz.2 x) (hs z hz x hx) (fun _ _ => rfl) (ht z hz x hx) i j).symm

/-- Upgrade one differentiated equation using only its translated gradient
and the translated right-hand side in L². -/
theorem second_plots (ho : IsOpen Ω) (hU : IsOpen U) (hbU : Bornology.IsBounded U)
    (hP : IsOpen P) (hJ : UniqueDiffOn ℝ J) (n : Fin d)
    (hm : ∀ p ∈ P, MapsTo (Φ p) U Ω)
    (hb : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (b i)) (P ×ˢ univ))
    (hn : ∀ p ∈ P, ∀ x, b n p x = -1)
    (hd : ∀ i, ∀ p ∈ P, ∀ x ∈ U, HasDerivAt (fun r : ℝ => Φ (p + r • dir i) x)
      (dir i + b i p x • dir n) 0)
    {f g : ℝ → Space d → ℝ} (hf : ∀ t ∈ J, ContDiffOn ℝ ∞ (f t) Ω)
    (ht : ∀ t ∈ J, EqOn (negLap (f t)) (g t) Ω)
    (h₁ : ∀ i, L2Plot U (J ×ˢ P) (fun z x => partialD i (f z.1) (Φ z.2 x)))
    (h₂ : L2Plot U (J ×ˢ P) (fun z x => g z.1 (Φ z.2 x))) (i j : Fin d) :
    L2Plot U (J ×ˢ P) (fun z x => partialD i (partialD j (f z.1)) (Φ z.2 x)) := by
  refine hessian_plot hU hbU hP n hb hn
    (A := fun i j z x => partialD i (partialD j (f z.1)) (Φ z.2 x)) ?_ ?_ ?_ h₂ i j
  · intro z hz x hx
    exact partialD_comm ((hf z.1 hz.1).contDiffAt (ho.mem_nhds (hm z.2 hz.2 hx)))
  · intro z hz x hx
    exact ht z.1 hz.1 (hm z.2 hz.2 hx)
  · intro i j
    exact tangent_plot ho hU hP hJ n i hm (hd i) (f := fun t => partialD j (f t))
      (fun t ht => partialD_smooth ho (hf t ht) j) (h₁ j)

/-- Elimination of all normal derivatives for an interior Poisson tower.
The two base estimates are L² and the variational energy estimate, both
with the graph translations as additional parameters. -/
theorem all_partialWord_plots (ho : IsOpen Ω) (hU : IsOpen U)
    (hbU : Bornology.IsBounded U) (hP : IsOpen P) (h0 : 0 ∈ P)
    (hJ : UniqueDiffOn ℝ J) (n : Fin d)
    (hid : EqOn (Φ 0) id U)
    (hm : ∀ p ∈ P, MapsTo (Φ p) U Ω)
    (hb : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (b i)) (P ×ˢ univ))
    (hn : ∀ p ∈ P, ∀ x, b n p x = -1)
    (hd : ∀ i, ∀ p ∈ P, ∀ x ∈ U, HasDerivAt (fun r : ℝ => Φ (p + r • dir i) x)
      (dir i + b i p x • dir n) 0)
    {F : ℕ → ℝ → Space d → ℝ} (hf : ∀ k, ∀ t ∈ J, ContDiffOn ℝ ∞ (F k t) Ω)
    (ht : ∀ k, ∀ t ∈ J, EqOn (negLap (F k t)) (F (k+1) t) Ω)
    (hval : ∀ k, L2Plot U (J ×ˢ P) (fun z x => F k z.1 (Φ z.2 x)))
    (hgrad : ∀ k i, L2Plot U (J ×ˢ P) (fun z x => partialD i (F k z.1) (Φ z.2 x)))
    (w : List (Fin d)) (k : ℕ) :
    L2Plot U J (fun t => partialWord w (F k t)) := by
  let Q (w : List (Fin d)) (k : ℕ) :=
    L2Plot U (J ×ˢ P) (fun z x => partialWord w (F k z.1) (Φ z.2 x))
  have hQ (v : List (Fin d)) : ∀ l, Q v l ∧ ∀ i, Q (i :: v) l := by
    induction v with
    | nil => exact fun l => ⟨hval l, hgrad l⟩
    | cons j v ih =>
      intro l
      refine ⟨(ih l).2 j, fun i => ?_⟩
      exact second_plots ho hU hbU hP hJ n hm hb hn hd
        (f := fun t => partialWord v (F l t)) (g := fun t => partialWord v (F (l+1) t))
        (fun t ht' => partialWord_smooth ho (hf l t ht') v)
        (fun t ht' => negLap_partialWord ho (hf l t ht') (ht l t ht') v)
        (ih l).2 (ih (l+1)).1 i j
  have ha : ContDiffOn ℝ ∞ (fun t : ℝ => (t,(0 : Space d))) J :=
    contDiffOn_id.prodMk contDiffOn_const
  refine ((hQ w k).1.comp ha (fun _ ht => ⟨ht,h0⟩)).congrOn hU ?_
  intro t _ x hx
  exact congrArg (partialWord w (F k t)) (hid hx)

end Kirchhoff.Weights.Domains.BoundaryJet
