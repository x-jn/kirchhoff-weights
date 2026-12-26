module

public import Kirchhoff.Gevrey.ScaleExtract
import all Kirchhoff.Gevrey.ScaleExtract

@[expose] public section

/-!
# Timed extraction retaining the endpoint subsequence

The clock and all endpoint coordinates use a single increasing subsequence.
Its existence permits finite terminal inequalities to pass to the same
trajectory that carries the clock. We reuse the compact interval estimates
of `ScaleExtract` and retain its endpoint convergence witnesses.

Adapted from Jianuo Xu, `Analysis/Terminal` and `Analysis/TerminalData`,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Set Filter Duration Analysis.Limit
open Terminal (packet endSet)
open FixedTerminal (Approximation)
open scoped Topology NNReal


variable {β E : ℝ} (P : Approximation β E)

structure EndpointConvergence (w : P.Trajectory) (φ : ℕ → ℕ) : Prop where
  mono : StrictMono φ
  position : ∀ n, Tendsto (fun N => P.X (φ N) (start (P.d (φ N)) (φ N)) n) atTop (𝓝 (w.p n))
  velocity : ∀ n, Tendsto (fun N => P.V (φ N) (start (P.d (φ N)) (φ N)) n) atTop (𝓝 (w.q n))

theorem extract_timed_convergence : ∃ (w : P.Trajectory) (d : ℕ → ℝ) (φ : ℕ → ℕ),
    Timed w d ∧ EndpointConvergence P w φ := by
  have h₀ : ∀ _ : ℕ, (0 : ℝ) ∈ Icc 0 0 := fun _ => ⟨le_rfl, le_rfl⟩
  obtain ⟨φ, _, _, d, hφ, _, _, _, _, hd, hb, hs, he⟩ :=
    Duration.extract (B := fun _ => 0) (G := fun _ => 0)
      h₀ h₀ P.lo_pos P.hi_sum P.duration P.stopped
  let T := ∑' j, d j
  have hT : 0 < T := Duration.tsum_pos (fun j => (P.lo_pos j).trans_le (hb j).1) hs
  choose Lx hLx using P.lipschitz_X
  choose Lv hLv using P.lipschitz_V
  let A (N : ℕ) (t : ℝ) := Sum.elim (P.X (φ N) t) (P.V (φ N) t)
  have hL : ∀ i N, LipschitzWith (Sum.elim Lx Lv i) (fun t => A N t i) := by
    rintro (n | n) N
    · exact hLx n _
    · exact hLv n _
  have hA : ∀ N t i, |A N t i| ≤ 2 := by
    rintro N t (n | n)
    · exact (P.component_bounds _ t n).1
    · exact (P.component_bounds _ t n).2
  obtain ⟨ψ, hψ, a, _, _, ha⟩ :=
    diagonal_compact_lipschitz (a := A) (B := fun _ => 2) hL hA
  let ϕ := φ ∘ ψ
  have hϕ : StrictMono ϕ := hφ.comp hψ
  have hd' : ∀ j, Tendsto (fun N => P.d (ϕ N) j) atTop (𝓝 (d j)) :=
    fun j => (hd j).comp hψ.tendsto_atTop
  have he' : Tendsto (fun N => start (P.d (ϕ N)) (ϕ N)) atTop (𝓝 T) :=
    he.comp hψ.tendsto_atTop
  let x (t : ℝ) (n : ℕ) := a t (.inl n)
  let v (t : ℝ) (n : ℕ) := a t (.inr n)
  have hx : Converges T (P.X ∘ ϕ) x := fun _ _ n => ha _ isCompact_Icc (.inl n)
  have hv : Converges T (P.V ∘ ϕ) v := fun _ _ n => ha _ isCompact_Icc (.inr n)
  have hX : Majorant T (P.X ∘ ϕ) := by
    apply majorant P (fun _ _ _ => (P.component_bounds _ _ _).1)
    intro τ hτ
    obtain ⟨F, hF⟩ := compact_passive P hϕ hd' hs hτ
    exact ⟨F, hF.mono fun _ hN t ht n hn => (hN t ht n hn).1⟩
  have hV : Majorant T (P.V ∘ ϕ) := by
    apply majorant P (fun _ _ _ => (P.component_bounds _ _ _).2)
    intro τ hτ
    obtain ⟨F, hF⟩ := compact_passive P hϕ hd' hs hτ
    exact ⟨F, hF.mono fun _ hN t ht n hn => (hN t ht n hn).2⟩
  obtain ⟨p, hp, hxp⟩ := Trace.endpoint hT he' (Y := P.X ∘ ϕ) (y := x)
    (fun n => ⟨Lx n, fun N => hLx n (ϕ N)⟩) (fun _ ht => hx.coord ht)
  obtain ⟨q, hq, hvq⟩ := Trace.endpoint hT he' (Y := P.V ∘ ϕ) (y := v)
    (fun n => ⟨Lv n, fun N => hLv n (ϕ N)⟩) (fun _ ht => hv.coord ht)
  refine ⟨⟨T, x, v, p, q, hT, ?_, ?_, ?_, hxp, hvq, ?_⟩, d, ϕ,
    ⟨rfl, hb, hs, ?_⟩, hϕ, hp, hq⟩
  · exact modalSolution (b := fun _ => β) tendsto_const_nhds
      (fun N => P.dx (ϕ N)) (fun N => P.dv (ϕ N)) hx hv hX hV
  · intro t ht
    exact tendsto_nhds_unique_of_eventuallyEq
      (energy_tendsto (b := fun _ => β) tendsto_const_nhds hx hv hX hV ht)
      tendsto_const_nhds (Eventually.of_forall fun N => P.energy (ϕ N) t)
  · intro τ hτ
    obtain ⟨F, hF⟩ := compact_passive P hϕ hd' hs hτ
    refine ⟨F, fun t ht n hn => ?_⟩
    exact ⟨le_of_tendsto ((hx τ hτ n).tendsto_at ht).abs
        (hF.mono fun _ hN => (hN t ht n hn).1),
      le_of_tendsto ((hv τ hτ n).tendsto_at ht).abs
        (hF.mono fun _ hN => (hN t ht n hn).2)⟩
  · intro n
    have h := terminal_eventually P hϕ n
    exact ⟨le_of_tendsto (hp n).abs (h.mono fun _ hN => hN.1),
      le_of_tendsto (hq n).abs (h.mono fun _ hN => hN.2)⟩
  · intro t ht n hn
    let j := generation d t
    have hj := hϕ.tendsto_atTop.eventually (eventually_gt_atTop j)
    have hpos : ∀ᶠ N in atTop, 0 ≤ P.d (ϕ N) j :=
      hj.mono fun N hN => (P.lo_pos j).le.trans (P.duration _ _ hN).1
    have hmem : t ∈ Icc (start d j) (start d (j+1)) :=
      Ico_subset_Icc_self (Duration.generation_mem hs ht)
    obtain ⟨u, hu, hi⟩ := approx_mem_Icc (D := P.d ∘ ϕ) hd' hpos hmem
    have hpass := (hj.and hi).mono fun N h => P.passive _ _ h.1 _ h.2 n hn
    have hm := moving (Y := fun N t => P.X (ϕ N) t n)
      ⟨Lx n, fun N => hLx n (ϕ N)⟩ (hx.coord ht n) hu
    have hk := moving (Y := fun N t => P.V (ϕ N) t n)
      ⟨Lv n, fun N => hLv n (ϕ N)⟩ (hv.coord ht n) hu
    exact ⟨le_of_tendsto hm.abs (hpass.mono fun _ h => h.1),
      le_of_tendsto hk.abs (hpass.mono fun _ h => h.2)⟩

#print axioms extract_timed_convergence

end Kirchhoff.Gevrey.Scale
