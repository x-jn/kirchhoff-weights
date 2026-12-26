module

public import Kirchhoff.Gevrey.StationaryOrbitHalf
public import Kirchhoff.Gevrey.StationaryVariation
public import Kirchhoff.Gevrey.OrbitLocal

@[expose] public section

/-!
# Stationary return estimates for active orbits

Small total variation on deep tails and pointwise control on central
returns, uniformly in all choices of the counts, the finite endpoint
and the solution of the clipped equations.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Stationary

open Cascade Cascade.Trial Filter Real Finset Scale
open scoped Topology

variable {B : Box} {K : ℕ} {p : Pattern B K} {θ C G : ℝ} {D : ℕ}

/-- Explicit variation estimate for a single physical half. -/
theorem Deep.variation (o : Orbit p) (ht : Tails p C) (h : Deep o D θ)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (e : Fin (4*o.N)) (out : Bool)
    (hg : Green (period o (atNode o.w e out 0)) B.α θ G) :
    let n := o.w (mark e out)
    let η := B.tol o.J (e.val/4)
    (∑ i ∈ Ico (start out D) (stop out n D),
      activeCost o (atNode o.w e out i) (atNode o.w e out (i+1))) ≤
      G*(2*(C+1)) * ((n:ℝ)*η + 2/(1-exp (-B.α)) * (eps o.J + fade B.α D)) +
        2*(C+1) * (fade B.α D * (1/(1-exp (-B.α)))) + (n:ℝ)*η := by
  intro n η
  have hC := ht.nonneg
  have hη : 0 ≤ η := (tol_pos B.ha₀ _ _).le
  calc
    _ ≤ ∑ i ∈ Ico (start out D) (stop out n D), (‖inc (track o e out) i‖ +
        2*(C+1)*fade B.α (depth out n i) + η) := by
      apply sum_le_sum
      intro i hi
      exact cost_step o ht e out (deep_iff.mpr (mem_Ico.mp hi)).1
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, sum_fade,
        sum_const, Nat.card_Ico, span, nsmul_eq_mul]
      exact add_le_add (add_le_add ((h.half o ht hθ hθ' e out).variation hg le_rfl)
        (mul_le_mul_of_nonneg_left (fade_sum B.hα D _) (by positivity)))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n D)) hη)


/-- The scale is chosen after the cut depth, but before the counts,
the finite endpoint or any choice of a solution. -/
theorem Local.tv (h : Local p) : TV p := by
  obtain ⟨C,hC⟩ := exists_tails p
  obtain ⟨θ,G,hθ,hθ',hG,hg⟩ := uniform_period p
  let M := G*(2*(C+1))+1
  let E := G*(2*(C+1))*(2/(1-exp (-B.α)))
  let A := E+2*(C+1)*(1/(1-exp (-B.α)))
  have hc := hC.nonneg
  have hm : 0 ≤ M := by
    have := zero_le_one.trans hG
    unfold M
    positivity
  have hlim : Tendsto (fun D => A * fade B.α D) atTop (𝓝 0) := by
    simpa only [mul_zero] using (fade_tendsto B.hα).const_mul A
  intro δ hδ
  have hδ' : 0 < δ/3 := by positivity
  filter_upwards [h θ hθ, hlim.eventually_le_const hδ'] with D hD hF
  filter_upwards [hD, waits p, (Orbit.tendsto_J p).eventually (eventually_eps E hδ'),
    (Orbit.tendsto_J p).eventually (eventually_H_tol B.ha B.hshift B.hratio
      (M*(3+4*B.a)) hδ')] with o ho hw he hh e out
  change Deep o D θ at ho
  apply (ho.variation o hC hθ hθ' e out (hg _ _)).trans
  have hn := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (half_length o e out hw).2 (tol_pos B.ha₀ o.J (e.val/4)).le) hm
  have hH := hh (e.val/4) (e.val/4) le_rfl
  dsimp only [A,E,M,Box.H,Box.tol] at hn hH he hF ⊢
  linarith only [hn,hH,he,hF]


/-- The finitely many shallow increments only require the rough box
estimate. This bound also covers any half shorter than the chosen cut. -/
theorem TV.bounded (h : TV p) : BoundedTV p := by
  obtain ⟨D,hD⟩ := (h 1 one_pos).exists
  obtain ⟨C,hC⟩ := exists_tails p
  have hc := hC.nonneg
  let M := 6*(C+1)+1
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨D*M+1,by positivity,?_⟩
  filter_upwards [hD] with o ho e out
  let n := o.w (mark e out)
  let s := Ico (start out D) (stop out n D)
  let f (i : ℕ) := activeCost o (atNode o.w e out i) (atNode o.w e out (i+1))
  have hs : s ⊆ range n := by
    intro i hi
    exact mem_range.mpr (deep_iff.mpr (mem_Ico.mp hi)).1
  have hcard : (range n \ s).card ≤ D := by
    rw [card_sdiff_of_subset hs, card_range]
    unfold s
    rw [Nat.card_Ico, span]
    omega
  change (∑ i ∈ range n, f i) ≤ _
  rw [← sum_sdiff hs]
  apply add_le_add _ (ho e out)
  calc
    _ ≤ ∑ _i ∈ range n \ s, M := by
      apply sum_le_sum
      intro i _
      exact hC.coarse o (s := atNode o.w e out i) (t := atNode o.w e out (i+1))
        rfl (by simp)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hm

theorem Local.bounded (h : Local p) : BoundedTV p := h.tv.bounded


/-- On a long physical half the exterior cost and both boundary
layers decay at least as fast as the local tolerance. -/
theorem Deep.middle (o : Orbit p) (ht : Tails p C) (h : Deep o D θ)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (e : Fin (4*o.N)) (out : Bool)
    (hg : Green (period o (atNode o.w e out 0)) B.α θ G)
    (hl : Layers B.a B.shift B.α o.J D) (hw : Waits B.a B.shift K o.J o.w)
    {i : ℕ} (hi : o.w (mark e out) ≤ 3*i) (hi' : 3*i ≤ 2*o.w (mark e out)) :
    activeCost o (atNode o.w e out i) (atNode o.w e out (i+1)) ≤
      (5*G*(2*(C+1))+2*(C+1)+1) * B.tol o.J (e.val/4) := by
  have hn := (half_length o e out hw).1
  have hlong := hl.long _ _ hn
  have hc := ht.nonneg
  have hdepth : o.w (mark e out) ≤ 4*depth out (o.w (mark e out)) i := by
    cases out <;> simp only [depth,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have hf := (central_decay B.hα hdepth).trans (hl.small _ _ hn)
  rw [← fade_pow] at hf
  have hh := hl.middle (h.half o ht hθ hθ' e out) hg le_rfl hn hi hi'
  apply (cost_step o ht e out (show i < o.w (mark e out) by omega)).trans
  unfold inc
  unfold Box.tol
  linarith only [hh,mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*(C+1) by positivity)]


theorem Local.central (h : Local p) : Central p := by
  obtain ⟨C,hC⟩ := exists_tails p
  obtain ⟨θ,G,hθ,hθ',hG,hg⟩ := uniform_period p
  obtain ⟨D,hD⟩ := (h θ hθ).exists
  have hc := hC.nonneg
  have hg' := zero_le_one.trans hG
  refine ⟨5*G*(2*(C+1))+2*(C+1)+1,by positivity,?_⟩
  filter_upwards [hD, waits p, (Orbit.tendsto_J p).eventually
    (eventually_layers B.ha B.hshift B.hratio B.hα D)] with o ho hw hl s t hs he hz
  change Deep o D θ at ho
  obtain ⟨out,i,h₁,h₂,hi,hi'⟩ := central_step hs he hz
  have hh := ho.middle o hC hθ hθ' s.1 out (hg _ _) hl hw hi hi'
  simp only [h₁,h₂] at hh
  exact hh

#print axioms uniform_period
#print axioms Deep.half
#print axioms Deep.variation
#print axioms Local.tv
#print axioms Local.bounded
#print axioms Local.central


/-- Uniform stationarity for every physical active orbit of a fixed
pattern. No hypothesis about the clipped solver, the cutoff, the
integer selection or the passive transport is required. -/
theorem stationarity (p : Pattern B K) : TV p ∧ BoundedTV p ∧ Central p := by
  have h := orbit_local p
  exact ⟨h.tv,h.bounded,h.central⟩

#print axioms stationarity


end Kirchhoff.Gevrey.Stationary
