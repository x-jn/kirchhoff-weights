module

public import Damping.UniquenessJoint
public import Damping.UniquenessNarrow

@[expose] public section

/-!
# The limiting equation along each physical parameter curve

Local uniform convergence is per label. The nonlinear coefficient is
identified directly from the spectral profiles, by summable domination
on the product filter of truncation index and time.
-/

noncomputable section
namespace Damping.Clusters.Narrow

open MeasureTheory Set Filter Kirchhoff.Weights Kirchhoff.Weights.Cluster Damping.SpectralTail
open scoped Topology

variable {ι Y H α : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ} {c r d : ι → ℝ}
  {β : ℝ} (F : Narrow ι U ω γ c r) (hβ : β ≤ 1)
  (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))

variable [CompleteSpace H] {l : Filter α} [l.NeBot] {T : ℝ}
  {τ : ℕ → ℝ} {τN : α → ℕ → ℝ} {A : ℕ → Finset ι} {b : ι → ℝ}
  {Z : α → ℝ → ι → Pair} {G : α → ℝ → Curves (Balls β γ d r)}
  {z : ℝ → ι → Pair} {h : ℝ → Curves (Balls β γ d r)}


theorem motion_of_approximants
    (hz : ∀ i, ContinuousOn (fun t => z t i) (Ico 0 T))
    (hh : ∀ i, ContinuousOn (fun t => h t i) (Ico 0 T))
    (hlim : Tendsto τ atTop (𝓝 T)) (hN₀ : ∀ᶠ n in l, τN n 0 = 0)
    (hN : ∀ j, Tendsto (fun n => τN n j) l (𝓝 (τ j)))
    (hZ : ∀ a ∈ Ico 0 T, ∀ i,
      TendstoUniformlyOn (fun n t => Z n t i) (fun t => z t i) l (Icc 0 a))
    (hG : ∀ a ∈ Ico 0 T, ∀ i,
      TendstoUniformlyOn (fun n t => G n t i) (fun t => h t i) l (Icc 0 a))
    (hm : ∀ j, ∀ᶠ n in l, F.Motion hβ hd (Icc 0 (τN n j)) (Z n) (G n))
    (hpass : ∀ j, ∀ᶠ n in l, ∀ t ∈ Ico (τN n j) (τN n (j+1)), ∀ i ∉ A j,
      ‖Z n t i‖ + ‖G n t i‖ ≤ b i)
    (hb : Summable b) :
    F.Motion hβ hd (Ico 0 T) z h := by
  intro i x t ht
  let q := F.curve hβ hd i x
  let Y := fun n s => Z n s i + G n s i q
  let y := fun s => z s i + h s i q
  let C := fun n s => β + F.strainSum hβ hd (Z n s) (G n s)
  let c₀ := β + F.strainSum hβ hd (z t) (h t)
  let B := fun n s =>
    (q.val.1 * (Y n s).2, -q.val.1 * C n s * (Y n s).1 - q.val.2 * (Y n s).2)
  have hY (s : ℝ) (hs : s ∈ Ico 0 T) :
      Tendsto (fun n => Y n s) l (𝓝 (y s)) :=
    ((hZ s hs i).tendsto_at (right_mem_Icc.mpr hs.1)).add
      (((ContinuousMap.evalCLM ℝ q).continuous.tendsto _).comp
        ((hG s hs i).tendsto_at (right_mem_Icc.mpr hs.1)))
  have hdY (j : ℕ) : ∀ᶠ n in l, ∀ r ∈ Icc 0 (τN n j),
      HasDerivWithinAt (Y n) (B n r) (Icc 0 (τN n j)) r :=
    (hm j).mono fun n hn => hn i x
  refine deriv_of_prefix ht hY hlim hN hdY ?_
  let L := l ×ˢ 𝓝[Ico 0 T] t
  have hZ' (k : ι) : Tendsto (fun m : α × ℝ => Z m.1 m.2 k) L (𝓝 (z t k)) :=
    joint_limit (hz k t ht) (fun a ha => hZ a ha k) ht
  have hG' (k : ι) : Tendsto (fun m : α × ℝ => G m.1 m.2 k) L (𝓝 (h t k)) :=
    joint_limit (hh k t ht) (fun a ha => hG a ha k) ht
  have : (𝓝[Ico 0 T] t).NeBot := nhdsWithin_neBot_of_mem ht
  have hC : Tendsto (fun m : α × ℝ => C m.1 m.2) L (𝓝 c₀) := by
    have hs : ∀ᶠ m : α × ℝ in L, 0 ≤ m.2 :=
      tendsto_snd.eventually (mem_of_superset self_mem_nhdsWithin Ico_subset_Ici_self)
    exact (F.strain_at_times hβ hd (l := L) (s := Prod.snd) (Z := fun m => Z m.1) (G := fun m => G m.1)
      (τN := fun m => τN m.1) (A := A) (z := z t) (h := h t) hs
      (tendsto_snd.mono_right nhdsWithin_le_nhds) ht.2 hlim
      (tendsto_fst.eventually hN₀) (fun j => (hN j).comp tendsto_fst) hZ' hG' hb
      (fun j => tendsto_fst.eventually (hpass j))).const_add β
  have hY' : Tendsto (fun m : α × ℝ => Y m.1 m.2) L (𝓝 (y t)) :=
    (hZ' i).add (((ContinuousMap.evalCLM ℝ q).continuous.tendsto _).comp (hG' i))
  exact (hY'.snd_nhds.const_mul q.val.1).prodMk_nhds
    (((hC.const_mul (-q.val.1)).mul hY'.fst_nhds).sub (hY'.snd_nhds.const_mul q.val.2))

end Damping.Clusters.Narrow
