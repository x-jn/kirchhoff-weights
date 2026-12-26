module

public import Kirchhoff.Slow.TripleFlight

@[expose] public section

/-!
# The two-mode supports of a three-mode flight

The injection of each active pair into the common three-mode system
depends on the endpoint. On that support the initial section state is
the zero extension of the actual planar state, and the exact physical
flow intertwines the two injections.
-/

noncomputable section

open Set

namespace Kirchhoff.Slow.TripleFlight

open Section (Side)
open PhysicalLift
open Coordinates (Pair Point)
open Flight (ν μ)

/-- The three physical frequencies, in the specified order. -/
def freq (σ : Order) (s : Side) (δ ε : ℝ) := frequencies σ (ν s) (μ s) δ ε

/-- Initial physical state at the prescribed energy. -/
def initial (σ : Order) (s : Side) (ε : ℝ) (x : Point) : Triple :=
  pack σ (Rotation.lift ε (Section.embed s Flight.β Flight.level (ε, x)))

theorem initial_energy (σ : Order) (s : Side) (ε : ℝ) (x : Point)
    (h : Section.Valid s Flight.β Flight.level (ε, x)) :
    Modal.energy Flight.β (initial σ s ε x) = Flight.level := by
  rw [initial, energy_pack]
  exact h.fixed

abbrev firstTwo : Fin 2 ↪ Fin 3 := Fin.castSuccEmb

def support (σ : Order) (s : Side) (right : Bool) : Fin 2 ↪ Fin 3 :=
  firstTwo.trans ((order s right).trans σ.symm).toEmbedding

@[simp] theorem support_apply (σ : Order) (s : Side) (right : Bool) (k : Fin 2) :
    σ (support σ s right k) = order s right (firstTwo k) :=
  σ.apply_symm_apply _

theorem support_order (s : Side) (right : Bool) :
    support (order s right) s right = firstTwo := by
  ext k : 1
  exact (order s right).symm_apply_apply _

theorem freq_support (σ : Order) (s : Side) (right : Bool) (δ ε : ℝ) (k : Fin 2) :
    freq σ s δ ε (support σ s right k) = Flight.active s right δ ε k := by
  rw [← Flight.active_order, freq, frequencies, support_apply]
  rfl

theorem source_support (σ : Order) (s : Side) (right : Bool) (k : Fin 2) :
    source σ s (support σ s right k) = k := by
  rw [source, support_apply]
  cases s <;> cases right <;> fin_cases k <;> rfl

theorem orientation_support (σ : Order) (s : Side) (right : Bool)
    (l : ℤ → Itinerary.Node) (n : ℤ) :
    orientation σ s l n ∘ support σ s right = Certificate.BilateralFlight.orientation l n := by
  funext k
  simp [orientation, source_support]

variable {a : Pair}

theorem last_outside : (2 : Fin 3) ∉ range firstTwo := by
  rintro ⟨k, hk⟩
  fin_cases k <;> contradiction

theorem initial_axis (s : Side) (right : Bool) (ε : ℝ) (ha : a ∈ Certificate.Physical.domain) :
    initial (order s right) s ε (a, axis right) =
      Modal.liftState firstTwo (Certificate.Physical.initial a) := by
  rw [initial, Section.embed, Flight.root_axis s right ε ha, pack_axis]
  ext k <;> fin_cases k
  · exact (Modal.liftState_fst firstTwo (Certificate.Physical.initial a) 0).symm
  · exact (Modal.liftState_fst firstTwo (Certificate.Physical.initial a) 1).symm
  · exact (Modal.liftState_fst_zero firstTwo _ last_outside).symm
  · exact (Modal.liftState_snd firstTwo (Certificate.Physical.initial a) 0).symm
  · exact (Modal.liftState_snd firstTwo (Certificate.Physical.initial a) 1).symm
  · exact (Modal.liftState_snd_zero firstTwo _ last_outside).symm

/-- Embedding in a fixed numbering, even at the end where the
suppressed pair has switched. -/
theorem initial_support (σ : Order) (s : Side) (right : Bool) (ε : ℝ)
    (ha : a ∈ Certificate.Physical.domain) :
    initial σ s ε (a, axis right) =
      Modal.liftState (support σ s right) (Certificate.Physical.initial a) := by
  let e : Order := (order s right).trans σ.symm
  have hu (k : Fin 3) :
      ((initial σ s ε (a, axis right)).1 (e k), (initial σ s ε (a, axis right)).2 (e k)) =
        ((Modal.liftState firstTwo (Certificate.Physical.initial a)).1 k,
         (Modal.liftState firstTwo (Certificate.Physical.initial a)).2 k) := by
    rw [← initial_axis s right ε ha]
    simp [initial, pack, e]
  have he (k : Fin 3) : e k ∈ range (support σ s right) ↔ k ∈ range firstTwo := by
    change e k ∈ range (fun i => e (firstTwo i)) ↔ _
    simp only [mem_range, e.injective.eq_iff]
  have ht (k : Fin 3) :
      ((initial σ s ε (a, axis right)).1 (e k), (initial σ s ε (a, axis right)).2 (e k)) =
        ((Modal.liftState (support σ s right) (Certificate.Physical.initial a)).1 (e k),
         (Modal.liftState (support σ s right) (Certificate.Physical.initial a)).2 (e k)) := by
    rw [hu]
    by_cases hk : k ∈ range firstTwo
    · obtain ⟨i, rfl⟩ := hk
      rw [show e (firstTwo i) = support σ s right i from rfl]
      rw [Modal.liftState_fst, Modal.liftState_snd, Modal.liftState_fst, Modal.liftState_snd]
    · have hk' := mt (he k).mp hk
      rw [Modal.liftState_fst_zero _ _ hk, Modal.liftState_snd_zero _ _ hk,
        Modal.liftState_fst_zero _ _ hk', Modal.liftState_snd_zero _ _ hk']
  ext k <;> obtain ⟨i, rfl⟩ := e.surjective k
  · exact congrArg Prod.fst (ht i)
  · exact congrArg Prod.snd (ht i)

theorem flow_axis (σ : Order) (s : Side) (right : Bool) (δ ε : ℝ)
    (ha : a ∈ Certificate.Physical.domain) (t : ℝ) :
    Modal.flow Flight.β (freq σ s δ ε) (initial σ s ε (a, axis right)) t =
      Modal.liftState (support σ s right) (Nearby.G ((Flight.active s right δ ε, a), t)) := by
  rw [initial_support σ s right ε ha, Modal.flow_lift _ (freq_support σ s right δ ε)]
  rfl

end Kirchhoff.Slow.TripleFlight
