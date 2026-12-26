module

public import Damping.TransferView

@[expose] public section

/-!
# The actual marked chart of the guide

At a node it suffices to identify the current reading, the selected
duration, and the initial pairs in the appropriate signed frame. The
ideal coefficient on the whole return is recovered from these data.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Kirchhoff.Cascade
open Kirchhoff.Modal (State reflectPairs)
open Kirchhoff.Modal.Mark (Params start)
open Kirchhoff.Weights.Old (Period cutPeriod modalPeriod)
open Finset

variable {ι : Type*} [DecidableEq ι] {Q : Set (ℝ × ℝ)}
    {κ : Type} [Fintype κ] [DecidableEq κ] {i k : κ}

def launch (b : Cut i k) (j : Fin 3) (p : Params i) : State κ :=
  if j = 2 then start (b.target p) else start p

theorem cut_period (b : Cut i k) (j : Fin 3) (p : Params i) :
    cutPeriod b j p = modalPeriod p.1.1.1 p.1.2 (launch b j p) (b.time j p) := by
  fin_cases j <;> rfl

structure Signed (F : Trace ι) (X : Guide ι Q) (u : ℕ)
    (b : Cut i k) (j : Fin 3) (p : Params i) : Prop where
  base : p.1.1.1 = (X.source u).val.1
  time : X.duration u (X.source u) = b.time j p
  pairs : ∃ E : κ ↪ ι, ∃ e : κ → ℝ, F.active u = univ.map E ∧
    (∀ i, X.idealFreq u (E i) = p.1.2 i) ∧ (∀ i, e i ^ 2 = 1) ∧
    View.project E (X.y u (X.source u)) (X.w u (X.source u)) 0 =
      reflectPairs e (launch b j p)

variable {F : Trace ι} {X : Guide ι Q} {u n : ℕ}
    {b : Cut i k} {d : Fin 3} {p : Params i}
    {a R C J T m : ℝ} {U S H : ℕ → ℝ} {w : ℕ → ℕ}

theorem Signed.period (h : Signed F X u b d p)
    (hs : X.AtStep F a R C J T m U S H w n u) :
    Period.Close (X.period F u (X.source u)) (cutPeriod b d p) 0 := by
  obtain ⟨E,e,ha,hη,he,hz⟩ := h.pairs
  rw [cut_period,h.base,← h.time]
  exact View.signed_period hs.ideal.beta ha hη hs.ideal.sol he hz hs.idealHit.mem

end Damping.Transfer.Modal
