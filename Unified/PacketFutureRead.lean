module

public import Damping.TransferIndex
public import Damping.TransferRoutes
public import Damping.SparseReadings
public import Unified.InverseReference

@[expose] public section

/-!
# Moving readings for the true packet coefficient

The schedule is read at the source of each step. At a common node the
target of the preceding step and the source of the next one may differ.
The parameter table can use full packet masses and kinetic energies.
There is no scalar equation imposed on the measured periods.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference (MovingMarks Four rates)
open Kirchhoff.Weights.Old (Period Readings visitPeriod)
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore

variable {p M : ℕ} [NeZero p] {c : Clock Bool p M}
    {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {v : Key → MarkTemplates.Pair} {d₀ : Key → ℝ}
    {n : MovingMarks β E B V v d₀} {P : CutAssembly.System a f g β E v d₀}
    {X : Four n P} {b : Values p} {Q : Set (ℝ × ℝ)}

structure PacketSample (c : Clock Bool p M) (X : Four n P) (b : Values p)
    (Q : Set (ℝ × ℝ)) where
  frame : ∀ u, (P u).b.frame = CutFrame.frame u
  Y : c.State
  params : Bootstrap.Parameters c.m (ℝ × ℝ)
  nominal : (β,E) ∈ Q
  area : ∀ e i, params e i ∈ Q

namespace PacketSample

variable (s : PacketSample c X b Q) {R A : ℝ} {U : ℕ → ℝ} {Z : ℕ → Period}

def point (e : Fin M) (i : c.Time e) : Q := ⟨s.params e i,s.area e i⟩

def refState : c.State := fun e i => signedTable c.m b X s.frame e i (s.params e i)

def gap (e : Fin M) (i : c.Time e) := ‖s.Y e i - s.refState e i‖

def q := sourceAt c s.point ⟨(β,E),s.nominal⟩

def t := targetAt c s.point ⟨(β,E),s.nominal⟩

def x := collect c (fun e i _ => s.gap e i) 0

/-- The local comparison is against the moving ideal source in the
same chart. The rate vector is the one used by the chosen cut. -/
def PacketClose (R A : ℝ) (U : ℕ → ℝ) (Z : ℕ → Period) : Prop :=
  ∀ (e : Fin M) (i k : c.Time e), k.val = i.val+1 →
    let j := c.stamp e i
    let d := Fin.ofNat 4 e.val
    Period.Close (Z j)
      (visitPeriod X d (s.params e i,rates a f g d (Profile.factors b (e.val/4))) i.val)
      (A * (s.gap e i + radius a R U c.short c.long c.out j))

def packetVisit (j : ℕ) : Period :=
  let d := Fin.ofNat 4 (c.owner j)
  visitPeriod X d ((s.q j).val,rates a f g d (Profile.factors b (c.owner j/4)))
    (stamp c.short c.long c.out (c.owner j) j)

/-- Extra local comparison costs enter the tame sum. The constants for
the long periodic orbits are left unchanged. -/
def packetRead (R A : ℝ) (U : ℕ → ℝ) (Z : ℕ → Period) : Readings Q where
  arc := Z
  guide := s.packetVisit
  source := s.q
  arrive := s.t
  deviation j := max 1 A * s.x j + (max 1 A - 1) * radius a R U c.short c.long c.out j
  sigma _ := 0

theorem q_at (e : Fin M) {i k : c.Time e} (hk : k.val = i.val+1) :
    s.q (c.stamp e i) = s.point e i := source_at c _ _ e hk

theorem t_at (e : Fin M) {i k : c.Time e} (hk : k.val = i.val+1)
    (hj : c.stamp e i+1 < c.N) :
    s.t (c.stamp e i) = s.point e k := target_at c _ _ e hk hj

theorem x_at (e : Fin M) {i k : c.Time e} (hk : k.val = i.val+1) :
    s.x (c.stamp e i) = s.gap e i := collect_at c (fun e i _ => s.gap e i) 0 e hk

theorem packetVisit_at (e : Fin M) {i k : c.Time e} (hi : k.val = i.val+1) :
    let d := Fin.ofNat 4 e.val
    s.packetVisit (c.stamp e i) =
      visitPeriod X d (s.params e i,rates a f g d (Profile.factors b (e.val/4))) i.val := by
  have hstamp : stamp c.short c.long c.out e.val (c.stamp e i) = i.val := by
    rw [stamp,flight,c.stamp_eq]
    change (↑(c.center e.val + (i.val + ↑(c.m.left e)).toNat) : ℤ) -
      ↑(c.center e.val + c.m.left e) = i.val
    have := i.property.1
    omega
  dsimp only [packetVisit]
  rw [c.owner_eq (c.stamp_mem e i).1 (c.stamp_lt hi),s.q_at e hi,hstamp]
  rfl

theorem x_nonneg {j : ℕ} (hj : j < c.N) : 0 ≤ s.x j := by
  obtain ⟨e,i,k,rfl,hk⟩ := c.locate hj
  rw [s.x_at e hk]
  exact norm_nonneg _

theorem packet_deviation (hw : Schedule a R U c.short c.long)
    (A : ℝ) (Z : ℕ → Period) {j : ℕ} (hj : j < c.N) :
    0 ≤ (s.packetRead R A U Z).deviation j :=
  add_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (s.x_nonneg hj))
    (mul_nonneg (sub_nonneg.mpr (le_max_left _ _)) (hw.radius_pos _ _).le)

variable {s}

theorem PacketClose.track (h : s.PacketClose R A U Z) (hw : Schedule a R U c.short c.long)
    {Y : ℝ} (hY : 1 ≤ Y) {j : ℕ} (hj : j < c.N) :
    let l := s.packetRead R A U Z
    Period.Close (l.arc j) (l.guide j)
      (Y * (l.deviation j + radius a R U c.short c.long c.out j + l.sigma j)) := by
  obtain ⟨e,i,k,rfl,hk⟩ := c.locate hj
  dsimp only [packetRead]
  rw [s.packetVisit_at e hk,s.x_at e hk]
  refine (h e i k hk).mono ?_
  have hx : 0 ≤ s.gap e i := norm_nonneg _
  have hv := (hw.radius_pos c.out (c.stamp e i)).le
  refine (mul_le_mul_of_nonneg_right (le_max_right 1 A) (add_nonneg hx hv)).trans ?_
  rw [show max 1 A * s.gap e i + (max 1 A - 1) * radius a R U c.short c.long c.out (c.stamp e i) +
      radius a R U c.short c.long c.out (c.stamp e i) + 0 =
      max 1 A * (s.gap e i + radius a R U c.short c.long c.out (c.stamp e i)) by ring]
  exact le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans (le_max_left _ _))
    (add_nonneg hx hv)) hY

end PacketSample
end Damping.Transfer.Modal
