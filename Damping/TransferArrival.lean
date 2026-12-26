module

public import Damping.TransferChoose
public import Damping.TransferSmallGate

@[expose] public section

/-!
# The physical passage stops on the moving gate

Use the tame error of the single source step to locate a root in
the interior of both gates. Uniqueness on the fixed interval identifies
this root with the duration in the physical passage. No estimate of
an angular shift over an entire wait occurs.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Damping.Arcs Damping.Waits
open Kirchhoff.Unified.Stage (radius)

variable {ι : Type*} [DecidableEq ι] {Q : Set (ℝ × ℝ)}
    {F : Trace ι} {w : Row ι} {q : Q} {n u : ℕ}
    {a R B L C T m J D δ ε ε₀ κ τ d ν : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ}

theorem Entry.recorded (h : Entry w F u q a R J ε U S H p)
    (hr : w.Regular Q C T J m D δ)
    (hf : F.Valid a R B L C T ε₀ U S H p n) (hu : u < n)
    (hJ : 1+C^2*T ≤ J) (hκ : Tiny C T J m δ d κ)
    (he : ε + radius a R U S H p u ≤ κ) (hq : |w.time q - τ| ≤ d/4)
    (h₀ : let i := w.place w.exit
      Hit T τ d 1 ν (relative a R (nodeGen S H p u) F.frequency i)
        (F.x u i) (F.v u i) (F.duration u)) :
    let i := w.place w.exit
    Hit T (w.time q) δ 1 m (relative a R (nodeGen S H p u) F.frequency i)
      (F.x u i) (F.v u i) (F.duration u) := by
  have hp := ((hf.box u hu).schedule.radius_pos p u).le
  obtain ⟨h₁,h₂,h₃⟩ := hκ _ ⟨add_nonneg h.nonneg hp,he⟩
  obtain ⟨t,ht,hv⟩ := h.hit hr hf hu hJ h₁ h₂
  exact same_broad ht h₀ hq (hv.trans_lt h₃)

end Damping.Transfer.Modal

