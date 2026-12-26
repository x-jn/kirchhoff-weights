module

public import Unified.RestoreWindow
public import Unified.RestorePast
public import Unified.JoinPrefix

@[expose] public section

/-!
# From solved stages to the compactness estimates

This file collects the physical consequences of the coupled equations.
For complete generations the two expressions for the number of steps
agree. The empty stage uses the empty chain and requires no shooting.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore

open Cascade Cascade.EdgeTypes
open Damping.Arcs
open Cascade.Trial.Active (Periods)
open Set Filter

variable {σ : Type} {p M N : ℕ} [NeZero p]
    {a R β α μ E d T A K : ℝ} {ω δ : Label → ℝ}
    {U S₀ H : ℕ → ℝ} {out : ℕ → ℕ}

namespace Clock

/-- Data extracted from one solution of the simultaneous map. The
positions and velocities at the junctions are not included. -/
structure Shot (c : Clock σ p M) (a R β α μ E d T : ℝ) (ω δ : Label → ℝ) where
  z : c.Path
  r : Run
  ε : ℕ → ℝ
  launch : c.Launched a R β ω δ ε z r
  stop : c.Stopped a R ω ε r
  equations : c.Equations a R β ω δ z r
  first : z.2.2 0 = E
  orientation : |ε 0| = 1
  root : 0 ≤ c.margin β z 0
  small : c.Small α z
  past : c.Prepared μ z
  duration : ∀ s < c.N, r.D s ∈ Icc d T

variable {c : Clock σ p M}

def shot_of_solves {q : Passive.Constants} {J W : ℕ}
    {B : c.Box} {P Q : Periods (S (p := p) (σ := σ))}
    {X : B.box → c.State} {L : B.box → Weights.Inverse.Bands c.m S}
    {Y : B.box → Run} {t : B.box} {ε : ℕ → ℝ} {route : HalfStay.Route}
    (hf : B.Solves P Q (fun y => c.activeOut (Y y)) X L
      (fun y => c.transfer a R β ω δ (Y y)) (fun y => c.exponentAt a R δ (Y y))
      (fun y => c.cost a R δ (Y y)) t)
    (h : c.Launched a R β ω δ ε t.val (Y t)) (ht : c.Stopped a R ω ε (Y t))
    (hε : |ε 0| = 1) (hm : 0 ≤ c.margin β t.val 0) (hE : B.E = E)
    (hr : ∀ b : c.Slot, ∀ u : b.Local c.N, B.rad b u =
      Damping.Waits.cutoff α c.short (c.slotLabel b).1)
    (hu : Passive.Uniform q a R α μ U c.short c.long J W) (hJ : 2 ≤ J)
    (hS : ∀ i, c.short (i+1) ≤ 2*c.short i)
    (hl : ∀ k j, Cascade.MarkedFrames.Block (P k j))
    (hq : ∀ k j, Cascade.MarkedFrames.Block (Q k j))
    (hroute : Weights.Phase.PreparationRate route μ)
    (hp : c.TrackedPast q a R α μ U J W route P Q (L t)
      (c.transfer a R β ω δ (Y t)) (c.exponentAt a R δ (Y t)))
    (hd : ∀ s < c.N, (Y t).D s ∈ Icc d T) :
    c.Shot a R β α μ E d T ω δ :=
  ⟨t.val,Y t,ε,h,ht,equations_of_solves (A := Y) hf,t.property.2.2.2.2.trans hE,
    hε,hm,c.small_box t hr,
    prepared_of_solves hf hu hJ hS hl hq (c.small_box t hr) hroute hp,hd⟩

namespace Shot

variable (y : c.Shot a R β α μ E d T ω δ)
    (hw : Schedule a R U c.short c.long) (hω : ∀ l ∈ support M, 0 < ω l)

def chain : Join.Chain β ω δ c.N :=
  y.equations.chain y.launch y.stop hw.apos hw.rpos hω y.orientation y.root

theorem energy_zero : c.energyAt y.z 0 = E := by
  rw [c.energyAt_eq y.z (Nat.zero_le _)]
  exact y.first

theorem level_zero (hM : 0 < M) : (y.chain hw hω).level 0 0 = E := by
  have hn : 0 < c.N := c.center_zero.symm.trans_lt (c.strict hM)
  exact (y.equations.energy_start y.launch y.stop hw.apos hw.rpos hω y.orientation y.root hn).trans
    y.energy_zero

include hw in
theorem energy_le (hδ : ∀ l ∈ support M, 0 ≤ δ l) {s : ℕ} (hs : s ≤ c.N) :
    c.energyAt y.z s ≤ E := by
  induction s with
  | zero => exact y.energy_zero.le
  | succ s ih =>
    rw [y.equations.account_step hs]
    have hn : 0 ≤ c.cost a R δ y.r s :=
      (y.launch.restrict y.stop hs).loss_nonneg (y.stop.duration hs).1.le
        (fun l hl => div_nonneg (hδ _ hl) (c.unit_pos hw.apos hw.rpos s).le)
    exact (sub_le_self _ hn).trans (ih (Nat.le_of_succ_le hs))

theorem profile (ht : total a R U c.long ≤ 1)
    (hβ : 0 < β) (hβ' : β ≤ K) (hl : 1 ≤ K*β) (he : E ≤ K)
    (hK : a ≤ K) (hA : 0 ≤ A) (hR : A ≤ R) (h₁ : A*a ≤ K) (h₂ : (A*a)^2 ≤ K)
    (hf : ∀ l ∈ support M, |ω l| ≤ A * Damping.Waits.freq R a l.1)
    (hδ : ∀ l ∈ support M, 0 ≤ δ l ∧ δ l ≤ |ω l| ∧ δ l ≤ U l.1)
    (hc : SmallMoment a R α K T c.short) {s : ℕ} (hs : s < c.N) :
    (y.chain hw hω).Profile K (radius a R U c.short c.long c.out s) s := by
  have hstart := y.equations.energy_start y.launch y.stop hw.apos hw.rpos hω
    y.orientation y.root hs
  have he₀ := hstart.trans_le ((y.energy_le hw (fun i hi => (hδ i hi).1) hs.le).trans he)
  exact ⟨_,y.launch.window y.equations.agrees y.small hw ht hβ hβ' hl hK hA hR h₁ h₂ hf hδ
    hc hs he₀ (y.stop.duration hs).1.le (y.stop.duration hs).2.le (y.duration _ hs).2⟩

theorem passive_nodes {m s : ℕ} (hm : m < M)
    (hs : s ∈ Finset.Ico (c.center m) (c.center (m+1))) (l : Label)
    (hl : l ∈ (y.chain hw hω).I) (ha : l ∉ activeAt m) :
    amp ((y.chain hw hω).x s l 0) ((y.chain hw hω).v s l 0) ≤
      Damping.Waits.cutoff α c.short l.1 :=
  (c.passive_start y.launch y.equations.agrees y.small hm hs).2 l
    (Finset.mem_sdiff.mpr ⟨hl,ha⟩)

end Shot
end Clock
end Kirchhoff.Unified.Stage.Restore

namespace Kirchhoff.Unified.Stage.Restore

open Cascade Damping.Arcs Set Filter

variable {σ : Type}
    {a R β α μ E d T A K : ℝ} {ω δ : Label → ℝ} {γ : ℝ → ℝ}
    {U S H : ℕ → ℝ} {out : ℕ → ℕ}

private def empty (β : ℝ) (ω δ : Label → ℝ) : Join.Chain β ω δ 0 where
  I := ∅
  x := 0
  v := 0
  D := 0
  L := 0
  unit_pos := fun s hs => (Nat.not_lt_zero s hs).elim
  time_pos := fun s hs => (Nat.not_lt_zero s hs).elim
  solves := fun s hs => (Nat.not_lt_zero s hs).elim
  next_x := fun s hs => (Nat.not_lt_zero (s+1) hs).elim
  next_v := fun s hs => (Nat.not_lt_zero (s+1) hs).elim

private def Estimates (a R d T K α E μ : ℝ) (U S H : ℕ → ℝ)
    (out : ℕ → ℕ) (N : ℕ) {n : ℕ} (C : Join.Chain β ω δ n) : Prop :=
  (0 < N → C.level 0 0 = E) ∧
  (∀ s < n, C.D s ∈ Icc d T) ∧
  (∀ s < n, C.L s = Damping.Waits.freq R a (Damping.Waits.nodeGen S H out s)) ∧
  (∀ s < n, C.Profile K (radius a R U S H out s) s) ∧
  (∀ m < 4*N, ∀ s ∈ Finset.Ico (Damping.Waits.middle S H out m)
      (Damping.Waits.middle S H out (m+1)), ∀ l ∈ C.I, l ∉ activeAt m →
      amp (C.x s l 0) (C.v s l 0) ≤ Damping.Waits.cutoff α S l.1) ∧
  ∀ l : Label, 1 ≤ l.1 → l ≠ (1,Letter.F) → l ∈ C.I →
    C.x 0 l 0 ^ 2 + C.v 0 l 0 ^ 2 ≤ (4 * Real.exp (-μ * H (l.1-1))) ^ 2

/-- Produce all six estimates on one common family of complete
generations. The constants and the integer schedule are fixed before
the finite shooting problems are solved. -/
theorem finite_estimates (p : ℕ) [NeZero p] (e : Label ↪ ℕ)
    (hw : Schedule a R U S H) (ht : total a R U H ≤ 1)
    (hβ : 0 < β) (hβ' : β ≤ K) (hl : 1 ≤ K*β) (he : E ≤ K)
    (hK : a ≤ K) (hA : 0 ≤ A) (hR : A ≤ R) (h₁ : A*a ≤ K) (h₂ : (A*a)^2 ≤ K)
    (hf : ∀ l, freq (e l) ≤ A * Damping.Waits.freq R a l.1)
    (hδ : ∀ l, 0 ≤ Real.sqrt β * γ (freq (e l)) ∧
      Real.sqrt β * γ (freq (e l)) ≤ freq (e l) ∧ Real.sqrt β * γ (freq (e l)) ≤ U l.1)
    (hc : SmallMoment a R α K T S)
    (hs : ∀ N : ℕ, 0 < N → ∃ tag : ℕ → σ,
      Nonempty ((⟨tag,S,H,out⟩ : Clock σ p (4*N)).Shot a R β α μ E d T
        (fun l => freq (e l)) (fun l => Real.sqrt β * γ (freq (e l))))) :
    ∃ C : Join.Family e β γ (Join.boundary S H out),
      Join.FiniteEstimates a R d T K α E μ 4 U S H out C := by
  let ω := fun l => freq (e l)
  let δ := fun l => Real.sqrt β * γ (freq (e l))
  have hω (l : Label) : 0 < ω l := by unfold ω Kirchhoff.freq; positivity
  have h (N : ℕ) : ∃ C : Join.Chain β ω δ (Join.boundary S H out N),
      Estimates a R d T K α E μ U S H out N C := by
    by_cases hn : 0 < N
    · obtain ⟨tag,⟨y⟩⟩ := hs N hn
      let c : Clock σ p (4*N) := ⟨tag,S,H,out⟩
      have hpos : ∀ l ∈ support (4*N), 0 < ω l := fun l _ => hω l
      have hcN : Join.boundary S H out N = c.N := (Damping.Waits.middle_four S H out N).symm
      rw [hcN]
      refine ⟨y.chain hw hpos, fun _ => y.level_zero hw hpos (by omega),
        y.duration,fun _ _ => rfl, ?_, ?_, ?_⟩
      · intro s hsn
        refine y.profile hw hpos ht hβ hβ' hl he hK hA hR h₁ h₂ ?_ ?_ hc hsn
        · intro l _
          change |ω l| ≤ _
          rw [abs_of_pos (hω l)]
          exact hf l
        · intro l _
          change 0 ≤ δ l ∧ δ l ≤ |ω l| ∧ δ l ≤ U l.1
          rw [abs_of_pos (hω l)]
          exact hδ l
      · intro m hm s hsm l hli ha
        exact y.passive_nodes hw hpos hm hsm l hli ha
      · intro l hi hne hm
        exact y.past.initial y.launch y.equations.agrees hm hi hne
    · obtain rfl := Nat.eq_zero_of_not_pos hn
      rw [Join.boundary_zero]
      exact ⟨empty _ _ _,by simp [Estimates,empty]⟩
  choose C hC using h
  refine ⟨C,fun N => (hC N).1,fun N => (hC N).2.1,fun N => (hC N).2.2.1,
    fun N => (hC N).2.2.2.1,fun N => (hC N).2.2.2.2.1,?_⟩
  intro l hi hne
  exact Eventually.of_forall fun N => (hC N).2.2.2.2.2 l hi hne

end Kirchhoff.Unified.Stage.Restore
