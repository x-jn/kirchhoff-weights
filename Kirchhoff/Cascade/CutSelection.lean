module

public import Kirchhoff.Cascade.CutAssembly
public import Kirchhoff.Cascade.CutMarkedPersistence

@[expose] public section

/-!
# From nominal cuts to the four continued active families

The four source and target marks must be the prescribed physical states
and periods, in the time unit of their edge. Each continued family keeps
its own original return branches, sign choices and nominal cut orbit.
-/

noncomputable section

namespace Kirchhoff.Cascade.CutAssembly

open Set Function Filter Modal Modal.Mark Factors MarkTemplates BoundedContinuousFunction
open scoped Topology

abbrev nominalRates (a f g : ℝ) (r : Fin 4) : Rates r :=
  active (Profile.nominal a f g r)

theorem edge_nominalRates (a f g : ℝ) (r : Fin 4) :
    Cut.edge r (pair r) (nominalRates a f g r) = Profile.nominal a f g r := by
  have h := Cut.edge_active (pair := pair r) (placement r) (placement_inclusion r)
    (e := Profile.nominal a f g r) (a := a) (f := f) (g := g) ⟨_, rfl⟩
  exact (congrArg (Cut.edge r (pair r))
    (placement_active (Profile.nominal a f g r))).symm.trans h

/-- One nominal connection with the two particular full marked turns. -/
structure NominalEdge (a f g β E : ℝ) (y : Key → Pair) (T : Key → ℝ) (r : Fin 4) where
  b : Branches r
  v : Bool → Fin 2 → ℝ
  x : ℤ →ᵇ Chart r
  l : Chart r
  u : Chart r
  signs : ∀ d i, v d i ^ 2 = 1
  nominal : b.Nominal (Cut.params β E (nominalRates a f g r)) x l u
  source : start (Cut.params β E (nominalRates a f g r), l) =
    Cut.markedState a r (pair r) y v false (nominalRates a f g r)
  target : start (b.target (Cut.params β E (nominalRates a f g r), u)) =
    Cut.markedState a r (pair r) y v true (nominalRates a f g r)
  left : b.time 0 (Cut.params β E (nominalRates a f g r), l) =
    Cut.markedTime a r (pair r) T false (nominalRates a f g r)
  right : b.time 2 (Cut.params β E (nominalRates a f g r), u) =
    Cut.markedTime a r (pair r) T true (nominalRates a f g r)

variable {a f g β E : ℝ} {y : Key → Pair} {T : Key → ℝ} {V : Set Key} {r : Fin 4}

theorem near_endpoints (ha : 0 < a)
    (hV : ∀ i, V ∈ 𝓝 (key a false (Profile.nominal a f g i))) (r : Fin 4) :
    ∀ d, V ∈ 𝓝 (key a d (Cut.edge r (pair r) (nominalRates a f g r))) := by
  intro d
  rw [edge_nominalRates]
  cases d
  · exact hV r
  · rw [key_nominal ha]
    exact hV _

theorem NominalEdge.identities (N : NominalEdge a f g β E y T r)
    (ha : 0 < a) (hV : ∀ i, V ∈ 𝓝 (key a false (Profile.nominal a f g i)))
    (hsec : ∀ k ∈ V, y k ∈ sectionSet β E 0) :
    N.l = Cut.markedLeft a r (pair r) y N.v (nominalRates a f g r) ∧
    N.u = N.b.markedRight a r (pair r) y N.v (nominalRates a f g r) ∧
    ∀ d, N.v d 0 = 1 :=
  N.nominal.mark_identities (near_endpoints ha hV r) hsec N.signs N.source N.target

/-- All four native systems use the same mark and duration functions.
The original cut and its orbit are retained at the nominal parameters. -/
def Extends (P : System a f g β E y T)
    (N : (r : Fin 4) → NominalEdge a f g β E y T r) : Prop :=
  ∀ r, (P r).b = (N r).b ∧ (P r).v = (N r).v ∧
    (P r).x (nominalRates a f g r) = (N r).x

theorem nominal_mem (P : System a f g β E y T) (r : Fin 4) :
    Profile.nominal a f g r ∈ U P := by
  change (fun _ => 1) ∈ Profile.template a f g r ⁻¹' U P
  exact mem_of_mem_nhds (template_mem P r)

theorem Extends.nominal_data {P : System a f g β E y T}
    {N : (r : Fin 4) → NominalEdge a f g β E y T r} (h : Extends P N)
    (r : Fin 4) :
    let p := Cut.params β E (nominalRates a f g r)
    let e := Profile.nominal a f g r
    w P e = liftState (placement r) (start (p,(N r).x 0)) ∧
    L P e = (N r).b.leftTimes p (N r).x ∧
    R P e = (N r).b.rightTimes p (N r).x := by
  intro p e
  obtain ⟨hb, _, hx⟩ := h r
  let x := (P r).x (nominalRates a f g r)
  change liftState (placement r) (start (p,x 0)) = _ ∧
    (P r).b.leftTimes p x = _ ∧ (P r).b.rightTimes p x = _
  rw [show x = (N r).x from hx, hb]
  exact ⟨rfl, rfl, rfl⟩

theorem NominalEdge.continue_family (N : NominalEdge a f g β E y T r)
    (ha : 0 < a) (hV : ∀ i, V ∈ 𝓝 (key a false (Profile.nominal a f g i)))
    (hy : ContinuousOn y V) (hT : ContinuousOn T V)
    (hsec : ∀ k ∈ V, y k ∈ sectionSet β E 0)
    (hret : ∀ k ∈ V, flow β k.2 (y k) (T k) = y k) :
    ∃ P : Family a f g β E y T r, P.b = N.b ∧ P.v = N.v ∧
      P.x (nominalRates a f g r) = N.x := by
  obtain ⟨x, μ, C, K, W, hμ, hC, hK, hnom, _, ho, hnear, hx, hc, hm⟩ :=
    N.nominal.persist_marks (near_endpoints ha hV r) hy hT hsec hret N.signs
      N.source N.target N.left N.right
  exact ⟨⟨N.b, N.v, N.signs, W, ho, hnear, x, hx, μ, C, K, hμ, hC, hK, hc, hm⟩,
    rfl, rfl, hnom⟩

/-- The system is fixed on the parameter neighborhood before the band
width, period of the factor array, rounding scale or truncation is chosen. -/
theorem continue_system (N : (r : Fin 4) → NominalEdge a f g β E y T r)
    (ha : 0 < a) (hV : ∀ i, V ∈ 𝓝 (key a false (Profile.nominal a f g i)))
    (hy : ContinuousOn y V) (hT : ContinuousOn T V)
    (hsec : ∀ k ∈ V, y k ∈ sectionSet β E 0)
    (hret : ∀ k ∈ V, flow β k.2 (y k) (T k) = y k) :
    ∃ P : System a f g β E y T, Extends P N := by
  choose P hb hv hx using fun r => (N r).continue_family ha hV hy hT hsec hret
  exact ⟨P, fun r => ⟨hb r, hv r, hx r⟩⟩

end Kirchhoff.Cascade.CutAssembly
