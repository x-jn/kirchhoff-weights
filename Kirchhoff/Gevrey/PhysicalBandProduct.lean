module

public import Kirchhoff.Gevrey.PhysicalBandCells
public import Kirchhoff.Gevrey.MovingProductArcs
public import Kirchhoff.Gevrey.CausalClipping
public import Kirchhoff.Gevrey.ClippingTable

@[expose] public section

/-!
# Signed and positive normalization on physical bands

The sign is needed for approximation by the model. For propagation we
bound all consecutive subproducts with the actual positive divisors.
-/

noncomputable section

namespace Kirchhoff.Gevrey.PhysicalBand

open Cascade Cascade.Trial Cascade.Directions Cascade.BandTransport
open Cascade.BandLimit (Model)
open Cascade.HalfStay (Route)
open Cascade.Products (segment segment_succ)
open scoped Classical

variable {N K : ℕ} {w : ℕ → ℕ} {p : Route} {T : ℕ → Mode N → Transfer}
  {C τ : ℝ}

/-- Approximation on the individual signed normalized half-stays. -/
def Approx (p : Route) (K : ℕ) (w : ℕ → ℕ) (T : ℕ → Mode N → Transfer) (τ : ℝ) : Prop :=
  ∀ i : Mode N, ∀ r, r/2 < 4*N → r/2 ∈ bands K i.val →
    let h := half w (fun k => T k i) r
    let d := p.data i.val r
    ‖h.signed d - MovingProduct.model d (h.phase d)‖ ≤ τ

/-- Uniform control on every consecutive subproduct of a retained half. -/
def Bounded (p : Route) (K : ℕ) (w : ℕ → ℕ) (T : ℕ → Mode N → Transfer) (C : ℝ) : Prop :=
  ∀ i : Mode N, ∀ r, r/2 < 4*N → r/2 ∈ bands K i.val →
    (arcs p w (fun k => T k i) i.val r).Bounded C

def Subproducts (K : ℕ) (T : ℕ → Mode N → Transfer)
    (g : Node N w → Mode N → ℕ → ℝ) (M : ℝ) : Prop :=
  ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
    i.val ∉ supportAt (chart s) → ∀ u k, u+k ≤ spanLength (outerStamp K s i) (stamp s) →
      ‖segment (scaled (inward (fun j => T j i) (outerStamp K s i) (stamp s))
        (g s i)) u k‖ ≤ M

theorem Subproducts.prefixBounds {g : Node N w → Mode N → ℕ → ℝ}
    (h : Subproducts K T g C) : Clipping.PrefixBounds K T g C :=
  fun s hs i ha he k hk => h s hs i ha he 0 k (by simpa using hk)

theorem Subproducts.mono {g : Node N w → Mode N → ℕ → ℝ} {D : ℝ}
    (h : Subproducts K T g C) (hd : C ≤ D) : Subproducts K T g D :=
  fun s hs i ha he u k hk => (h s hs i ha he u k hk).trans hd

def signed (p : Route) (w : ℕ → ℕ) (A : ℕ → Transfer) (i : Label) (r : ℕ) : Op :=
  (half w A r).signed (p.data i r)

theorem signed_collect (p : Route) (w : ℕ → ℕ) (A : ℕ → Transfer) (i : Label) (r n : ℕ) :
    let a := Arcs.collect (arcs p w A i) r n
    ∃ σ : ℝ, |σ| = 1 ∧ σ • (a.weight⁻¹ • a.transfer) = segment (signed p w A i) r n := by
  induction n with
  | zero => exact ⟨1,abs_one,by simp [Arcs.collect]⟩
  | succ n ih =>
    obtain ⟨σ,hσ,ht⟩ := ih
    obtain ⟨σ',hσ',ht'⟩ := (half w A (r+n)).signed_eq (p.data i (r+n))
    let a := Arcs.collect (arcs p w A i) r n
    let b := arcs p w A i (r+n)
    change signed p w A i (r+n) = σ' • (b.weight⁻¹ • b.transfer) at ht'
    change σ • (a.weight⁻¹ • a.transfer) = _ at ht
    refine ⟨σ' * σ, by rw [abs_mul,hσ,hσ',one_mul], ?_⟩
    change (σ' * σ) • ((a.append b).weight⁻¹ • (a.append b).transfer) = _
    rw [Arcs.transfer_append, Arcs.weight_append, segment_succ, ht', ← ht, mul_inv_rev]
    apply ContinuousLinearMap.ext
    intro x
    change (σ' * σ) • ((b.weight⁻¹ * a.weight⁻¹) • b.transfer (a.transfer x)) =
      σ' • (b.weight⁻¹ • b.transfer (σ • (a.weight⁻¹ • a.transfer x)))
    rw [map_smul, map_smul]
    simp only [smul_smul]
    congr 1
    ring

/-- Reversing a whole band is linear adjugation on the product.
The same scalar sign works in both orientations. -/
theorem signed_band (p : Route) (w : ℕ → ℕ) (A : ℕ → Transfer)
    (K N : ℕ) (i : Label) (d : BandSide) :
    let a := band p w A K N i d
    ∃ σ : ℝ, |σ| = 1 ∧ σ • (a.weight⁻¹ • a.transfer) = Model.travel (signed p w A i) K N i d := by
  obtain ⟨σ,hσ,ht⟩ := signed_collect p w A i (Model.first K i d) (Model.size K N i d)
  refine ⟨σ,hσ,?_⟩
  cases d with
  | past => exact ht
  | future =>
    dsimp only [band, Model.travel, Model.orientBand, chronological]
    rw [Arcs.weight_reverse, Arcs.transfer_reverse, ← ht, adjugate_smul, adjugate_smul]

theorem retained (i : Mode N) (d : BandSide) {r : ℕ}
    (hl : Model.first K i.val d ≤ r)
    (hu : r < Model.first K i.val d + Model.size K N i.val d) : r/2 < 4*N := by
  have hi := mem_allLabels.mp i.property
  have h₀ : introEdge i.val ≤ 4*i.val.1 := Nat.sub_le _ _
  cases d with
  | past =>
    simp only [Model.first, Model.size, past_card] at hl hu
    omega
  | future =>
    simp only [Model.first, Model.size, future_card] at hl hu
    omega

theorem Approx.error (h : Approx p K w T τ) (i : Mode N) (d : BandSide) {r : ℕ}
    (hl : Model.first K i.val d ≤ r)
    (hu : r < Model.first K i.val d + Model.size K N i.val d) :
    ‖signed p w (fun k => T k i) i.val r - Causal.half p.model (phase p w T) i.val r‖ ≤ τ := by
  rw [← MovingProduct.model_eq_half, phase_mode]
  exact h i r (retained i d hl hu) (Model.covered i.val K N d hl hu)

theorem Bounded.band (h : Bounded p K w T C) (hC : 1 ≤ C) (i : Mode N) (d : BandSide) :
    (PhysicalBand.band p w (fun k => T k i) K N i.val d).Bounded (C^Model.width K) := by
  have hc : (chronological p w (fun k => T k i) K N i.val d).Bounded
      (C^Model.size K N i.val d) :=
    Arcs.bounded_collect hC (fun j hl hu =>
      h i j (retained i d hl hu) (Model.covered i.val K N d hl hu))
  have hu := hc.mono (pow_le_pow_right₀ hC (Model.size_le K N i.val d))
  cases d with
  | past => exact hu
  | future => exact hu.reverse

theorem Bounded.subproducts (h : Bounded p K w T C) (hC : 1 ≤ C) (hK : 0 < K) :
    Subproducts K T (divisors (w := w) p K T) (C^Model.width K) := by
  intro s hs i ha he r n hn
  have hi := inward_endpoint p (fun k => T k i) K hs ha he
  rw [← count_span p (fun k => T k i) hK hs ha he] at hn
  unfold divisors
  rw [scaled_segment_eq hi hn]
  exact h.band hC i (switchSide s) r n hn

end Kirchhoff.Gevrey.PhysicalBand
