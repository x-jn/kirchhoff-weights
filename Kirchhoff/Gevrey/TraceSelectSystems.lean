module

public import Kirchhoff.Gevrey.TraceSelectArcs
public import Kirchhoff.Gevrey.ScaleTrace

@[expose] public section

/-!
# Choosing matched trials with terminal transport

The far estimate concerns the very same clipped fixed point as the band
tests. It holds before selecting the count list. Once the tests succeed,
the estimate applies to the transfer of the matched arcs.
-/

noncomputable section
namespace Kirchhoff.Cascade.Trial.ArcTable

open Gevrey Filter
open Gluing (Pair)
open BandLimit (Model)

variable {N K : ℕ} {w : ℕ → ℕ} {e : Label ↪ ℕ}
  {a r η l u β E b ε τ ξ : ℝ} {H : ℕ → ℝ} {M : Model}

/-- The right component includes the terminal stamp and its left
endpoint. The estimate here runs backwards in chronological time. -/
def TerminalTransport (w : ℕ → ℕ) (K : ℕ) (H : ℕ → ℝ) (ξ : ℝ)
    (T : ℕ → Mode N → Transfer) : Prop :=
  ∀ (i : Mode N) (t : ℕ), t ≤ offset w (4*N) →
    offset w (4*min N (i.val.1+K+1)) ≤ t →
      ∀ z : Pair, ‖move (fun k => T k i) (offset w (4*N)) t z‖ ≤
        Real.exp (ξ * H i.val.1) * ‖z‖

theorem FixedFits.traceFar {A : ArcTable N w} {time : Table N w Pair → Node N w → ℝ}
    (h : A.FixedFits e r a η H l u β E) (hτ : A.τ = time A.x)
    (hf : TerminalTransport w K H ξ
      (fixedTransfer β E (fun i => freq (e i.val)) (fun j => r * a^j) time A.x)) :
    Scale.TraceFar A e r a β E H K ξ := by
  intro j hj i hi
  have ht : offset w (4*(j+K+2)) ≤ offset w (4*N) :=
    (offset_strictMono w).monotone (by omega)
  have hu : offset w (4*min N (i.val.1+K+1)) ≤ offset w (4*(j+K+2)) :=
    (offset_strictMono w).monotone (by omega)
  rw [← h.move_state hτ i le_rfl ht]
  exact hf i _ ht hu _

namespace ClippedProblem

variable {P : ClippedProblem N w}

def Transports (P : ClippedProblem N w) (e : Label ↪ ℕ) (r a β E b : ℝ)
    (H : ℕ → ℝ) (K : ℕ) (ξ : ℝ) : Prop :=
  ∀ x : P.Run e r a β E b K, TerminalTransport w K H ξ (P.transfer e r a β E x)

theorem Prepared.exists_trace (h : P.Prepared e r a η H l u β E b K) (hN : 0 < N)
    (hb : 0 < b) (ht : P.Transports e r a β E b H K ξ)
    (x : P.Run e r a β E b K) (hf : P.FitsModel M K e r a β E τ x)
    (hex : ∀ i : Label, i.1 ≤ N → ∀ (d : BandSide) (B : Causal.Band),
      Causal.Band.Fits M K ⟨w, N, P.phase x⟩ i d τ B → Causal.Band.Exact b B) :
    ∃ A : ArcTable N w, A.FixedFits e r a η H l u β E ∧ Scale.TraceFar A e r a β E H K ξ := by
  have hsafe : Clipping.Safe b K (P.transfer e r a β E x) (P.divisors x) P.direction := by
    intro s hs i hi hi'
    obtain ⟨d, hd⟩ := hf s hs i hi hi'
    exact (show b ≤ 2*b by linarith).trans (hex i.val (mem_allLabels.mp i.property) d _ hd).lower
  have hm := x.property.2.toMatches hb h.unit (h.selected x) hsafe
  obtain ⟨C,hC⟩ := exists_fixed_fits_same hN x.property.1 h.radii hm (h.control x)
  exact ⟨_,hC,hC.traceFar (time := P.time) rfl (ht x)⟩

end ClippedProblem

namespace Systems

def Transports (K : ℕ) (base : ℕ → ℕ) (e : Label ↪ ℕ)
    (r a β E b : ℝ) (H : ℕ → ℝ) (ξ : ℝ) (P : Systems) : Prop :=
  ∀ w, Causal.Window K base w → ∀ N, 0 < N →
    (P w N).Transports e r a β E b H K ξ

/-- The resulting table of counts is simultaneous at every cutoff.
The physical far bound survives the chronological selection. -/
theorem select_trace (h : M.FiniteTypes K) :
    ∃ ε τ b : ℝ, 0 < ε ∧ 0 < τ ∧ 0 < b ∧ b ≤ 1/4 ∧
      ∀ (base : ℕ → ℕ) (e : Label ↪ ℕ) (r a η : ℝ) (H : ℕ → ℝ) (l u β E ξ : ℝ) (P : Systems),
      Ready M K base e r a η H l u β E ε τ b P →
      Transports K base e r a β E b H ξ P →
      ∃ w : ℕ → ℕ, Causal.Window K base w ∧ ∀ N, 0 < N →
        ∃ A : ArcTable N w, A.FixedFits e r a η H l u β E ∧ Scale.TraceFar A e r a β E H K ξ := by
  obtain ⟨ε, τ, _, b, hε, hτ, _, hb, hb', hs⟩ := Causal.select_family.{0} h
  refine ⟨ε, τ, b, hε, hτ, hb, hb', ?_⟩
  intro base e r a η H l u β E ξ P hp ht
  obtain ⟨w, hw, hsel⟩ := hs base (runs P e r a β E b K) (phase P e r a β E b K) 1
    (fun w hw N hN => (hp.trials w hw N hN).nonempty) hp.comparison
  refine ⟨w, hw, fun N hN => ?_⟩
  obtain ⟨⟨x⟩, hx⟩ := hsel N hN
  exact (hp.trials w hw N hN).exists_trace hN hb (ht w hw N hN)
    x (hp.bands w hw N hN x) (hx x).2

end Systems

#print axioms FixedFits.traceFar
#print axioms ClippedProblem.Prepared.exists_trace
#print axioms Systems.select_trace

end Kirchhoff.Cascade.Trial.ArcTable
