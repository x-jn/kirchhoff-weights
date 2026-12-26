module

public import Weights.PhaseInduction
public import Weights.PhaseConverge

@[expose] public section

/-!
# Finite and infinite preparation under the same edge schedule

The finite states, all selected outgoing counts, the protected tests
and the limiting prepared bands are simultaneous. The free state
predicate and link relation are reserved for the analytic part of the
construction.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Filter
open scoped Topology

variable {r : HalfStay.Route} {K M : ℕ} {S H D : ℕ → ℝ}
    {B q δ A η C c θ μ : ℝ}
    {X : ℕ → Type*} (ok : ∀ M, (ℕ → ℕ) → X M → Prop)
    (link : ∀ M, (ℕ → ℕ) → X M → ℕ → X (M+1) → Prop)
    (transfer : ∀ M, X M → Label → ℕ → Op)

theorem iterate_prepared (initial : X 0) (hinit : ok 0 0 initial)
    (hdet : ∀ i j, (transfer 0 initial i j).det = 1)
    (hb : Budgeted η D) (hD : Budgeted (δ/4) D) (hδ : 0 < δ)
    (hall : UniformBands r S H K B q δ A η C c θ μ)
    (advance : ∀ M e x, ok M e x → (∀ j, e j ≤ width K) →
      RoutePass r S H e (transfer M x) K M (reserve η D M) →
      RegularPath r S H e K M (transfer M x) B q (allowance δ D M) →
      Advance (withReturns ok transfer r S H K B q δ D) link transfer r S H K η D M e x) :
    ∃ (e : ℕ → ℕ) (u : ℕ → ℕ → ℕ) (x : ∀ M, X M) (U : Label → ℕ → Op),
      u 0 = 0 ∧ x 0 = initial ∧ (∀ j, e j ≤ width K) ∧
      (∀ M, (∀ j, u M j ≤ width K) ∧ (∀ j < M, u M j = e j) ∧
        u (M+1) = schedule S H (u M) M (outgoing S H e M) ∧
        ok M (u M) (x M) ∧ link M (u M) (x M) (outgoing S H e M) (x (M+1))) ∧
      (∀ M, RegularPath r S H e K M (transfer M (x M)) B q (allowance δ D M) ∧
        LocalBounds r S H e K M (transfer M (x M)) A ∧
        PreparedBands r S H e K M (transfer M (x M)) C c θ μ) ∧
      StablePath r S H e K (fun M => transfer M (x M)) η D ∧
      (∀ i s, (U i s).det = 1) ∧ BandLimitAt S H e K (fun M => transfer M (x M)) U ∧
      (∀ i a b, MarkTest K r.H i a b →
        Tendsto (fun M => scores r S H e (transfer M (x M)) i a b)
          atTop (𝓝 (scores r S H e U i a b))) ∧
      (∀ M, RegularPath r S H e K M U B q δ ∧ RoutePass r S H e U K M η ∧
        LocalBounds r S H e K M U A ∧ PreparedBands r S H e K M U C c θ μ) := by
  obtain ⟨e,u,x,hu,hx,he,ha,hs⟩ :=
    iterate (withReturns ok transfer r S H K B q δ D) link transfer initial
      ⟨hinit,RegularPath.initial hdet⟩
      (fun m f y h hf hp => advance m f y h.1 hf hp h.2)
  have ht (m : ℕ) : RegularPath r S H e K m (transfer m (x m)) B q (allowance δ D m) := by
    obtain ⟨_,hm,_,⟨_,hr⟩,_⟩ := ha m
    exact hr.agree hm (fun _ _ _ => rfl) hr.1
  obtain ⟨U,hd,hlim,_,hp,hend⟩ := hs.prepared_transfers hb hD hδ hall ht
  refine ⟨e,u,x,U,hu,hx,he,?_,?_,hs,hd,hlim,hp,hend⟩
  · intro m
    obtain ⟨hw,hf,hg,⟨hy,_⟩,hl⟩ := ha m
    exact ⟨hw,hf,hg,hy,hl⟩
  intro m
  have hm := (ht m).mono ((hD.slack m).trans (by linarith : 3*δ/4 ≤ δ))
  obtain ⟨hl,hq⟩ := hall _ _ _ hm
  exact ⟨ht m,hl,hq (Pass.weaken (hs.1 m) (hb.bounds m).1)⟩

end Kirchhoff.Weights.Phase
