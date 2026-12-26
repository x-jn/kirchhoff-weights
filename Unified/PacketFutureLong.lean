module

public import Unified.PacketFutureRead
public import Damping.SparseReference

@[expose] public section

/-!
# The long halves for the packet readings

Both tails use the actual moving parameters of the packet table.
The left half precedes its central flight, while the right half starts
at the first node strictly after the last flight in the generation.
-/

noncomputable section
namespace Damping.Transfer.Modal.PacketSample

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference (MovingMarks Four rates)
open Kirchhoff.Weights.Old (Period Readings visitPeriod)
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Weights.Old (Reference inputs)
open Damping.Waits Damping.Sparse

variable {p M : ℕ} [NeZero p] {c : Clock Bool p M}
    {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {v : Key → MarkTemplates.Pair} {d₀ : Key → ℝ}
    {n : MovingMarks β E B V v d₀} {P : CutAssembly.System a f g β E v d₀}
    {X : Four n P} {b : Values p} {Q : Set (ℝ × ℝ)}
    {R A D Y δ μ N : ℝ} {K j u : ℕ} {U : ℕ → ℝ} {Z : ℕ → Period}
    {P₀ : Reference Q} {s : PacketSample c X b Q}

theorem packetVisit_owner (s : PacketSample c X b Q) {d : Fin 4}
    (ho : c.owner u = 4*j+d.val) :
    s.packetVisit u =
      visitPeriod X d ((s.q u).val,rates a f g d (Profile.factors b j))
        (stamp c.short c.long c.out (4*j+d.val) u) := by
  have hd : Fin.ofNat 4 (4*j+d.val) = d := Fin.ext (by rw [Fin.val_ofNat]; omega)
  dsimp only [packetVisit]
  rw [ho,hd,show (4*j+d.val)/4 = j by omega]

variable (h : Guidance X b P₀ δ D Y μ K)
include h

theorem mem (s : PacketSample c X b Q) (d : Fin 4) (j u : ℕ) :
    ((s.q u).val,rates a f g d (Profile.factors b j)) ∈ inputs a f g β E d δ :=
  ⟨((s.q u).val,_),⟨h.inside (s.q u).property,h.factors j⟩,rfl⟩

theorem outgoing (s : PacketSample c X b Q)
    (hl : c.center (4*j) ≤ u) (hu : u < flight c.short c.long c.out (4*j)) :
    Period.Close (s.packetVisit u) (P₀.outOrbit j (s.q u))
      (Y * Real.exp (-δ)^(flight c.short c.long c.out (4*j)-u)) := by
  have ht : u < c.center (4*j+1) := by
    rw [Clock.center,middle_succ,edgeSteps]
    unfold flight at hu
    omega
  have ho : c.owner u = 4*j+(0 : Fin 4).val := c.owner_eq hl ht
  rw [s.packetVisit_owner (d := 0) ho,← (h.ends _ j).1]
  change Period.Close (visitPeriod X 0 _ (stamp c.short c.long c.out (4*j) u)) _ _
  rw [show stamp c.short c.long c.out (4*j) u =
    -((flight c.short c.long c.out (4*j)-u : ℕ):ℤ) by unfold stamp; omega]
  exact (h.edges 0).left _ (mem h s 0 j u) _ (Nat.sub_pos_of_lt hu)

theorem incoming (s : PacketSample c X b Q)
    (hl : flight c.short c.long c.out (4*j+3) < u) (hu : u < c.center (4*(j+1))) :
    Period.Close (s.packetVisit u) (P₀.inOrbit j (s.q u))
      (Y * Real.exp (-δ)^(u-(layout c.short c.long c.out).after j)) := by
  have ht : u < c.center (4*j+3+1) := by
    rw [show 4*j+3+1 = 4*(j+1) by omega]
    exact hu
  have ho : c.owner u = 4*j+(3 : Fin 4).val :=
    c.owner_eq ((Nat.le_add_right _ _).trans hl.le) ht
  rw [s.packetVisit_owner (d := 3) ho,← (h.ends _ j).2]
  change Period.Close (visitPeriod X 3 _ (stamp c.short c.long c.out (4*j+3) u)) _ _
  rw [show stamp c.short c.long c.out (4*j+3) u =
    ((u-(layout c.short c.long c.out).after j : ℕ):ℤ)+1 by
      unfold flight at hl; unfold stamp layout flight; dsimp; omega]
  exact (h.edges 3).right _ (mem h s 3 j u) _

theorem PacketClose.local_read (hclose : s.PacketClose R A U Z)
    (hw : Schedule a R U c.short c.long) (hY : 1 ≤ Y)
    (hv : ∀ j < c.N, Period.Valid N (Z j)) :
    (s.packetRead R A U Z).Local P₀ (layout c.short c.long c.out)
      (radius a R U c.short c.long c.out) Y N (Real.exp (-δ)) c.N :=
  ⟨hv,fun _ hj => s.packet_deviation hw _ _ hj,
    fun j _ => (hw.radius_pos _ j).le,fun _ hu => hclose.track hw hY hu,
    fun _ _ _ hl hu => outgoing h s hl hu,fun _ _ _ hl hu => PacketSample.incoming h s hl hu⟩

end Damping.Transfer.Modal.PacketSample
