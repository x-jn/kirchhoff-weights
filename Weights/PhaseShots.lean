module

public import Weights.PhaseRun
public import Unified.RestoreUniform

@[expose] public section

/-!
# Shots for all complete generations under a common infinite schedule

The state at an intermediate stage uses its currently stored array of
counts. Later changes outside that stage do not enter the associated
chain, including its terminal index. Restricting the clock after
passing to the chain avoids any identification of dependent chart
types on distinct schedules.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase

open Cascade Unified Unified.Stage Filter
open Damping.Arcs (amp)
open Damping.Waits (nodeGen)
open Unified.Stage.Restore (Clock SmallMoment support)

/-- Parameters of the finite equations. An arbitrary real frequency
family and an embedding of the string frequencies have the same
interface. Positivity and the approximation bounds are stated
separately wherever they are used. -/
structure Modes where
  values : Label → ℝ

instance : Coe (Label → ℝ) Modes := ⟨fun ω => ⟨ω⟩⟩
instance : Coe (Label ↪ ℕ) Modes := ⟨fun e => ⟨fun i => Kirchhoff.freq (e i)⟩⟩

abbrev carrier (idx : Modes) (i : Label) := idx.values i

def drag (β : ℝ) (γ : ℝ → ℝ) (idx : Modes) (i : Label) :=
  Real.sqrt β * γ (carrier idx i)

@[simp] theorem carrier_real (ω : Label → ℝ) : carrier ω = ω := rfl

@[simp] theorem carrier_string (idx : Label ↪ ℕ) (i : Label) :
    carrier idx i = Kirchhoff.freq (idx i) := rfl

variable {σ : Type} {p : ℕ} [NeZero p]
    {a R β α μ E d T A L : ℝ} {γ : ℝ → ℝ} {idx : Label ↪ ℕ}
    {U S H : ℕ → ℝ} {out trial : ℕ → ℕ} {W K N M j : ℕ}

def ShotAt (σ : Type) (p : ℕ) [NeZero p] (a R β α μ E d T : ℝ) (γ : ℝ → ℝ)
    (S H : ℕ → ℝ) (idx : Modes) (M : ℕ) (out : ℕ → ℕ) : Prop :=
  ∃ tag : ℕ → σ,
    Nonempty ((⟨tag,S,H,out⟩ : Clock σ p M).Shot a R β α μ E d T
      (carrier idx) (drag β γ idx))

def PrefixShots (σ : Type) (p : ℕ) [NeZero p] (a R β α μ E d T : ℝ) (W : ℕ)
    (γ : ℝ → ℝ) (S H : ℕ → ℝ) (idx : Modes) : Prop :=
  ∃ out, Allowed S H W out ∧ ∀ N : ℕ, 0 < N →
    ∃ trial : ℕ → ℕ, (∀ m < 4*N, trial m = out m) ∧
      ShotAt σ p a R β α μ E d T γ S H idx (4*N) trial

theorem PrefixShots.of_shoots (h : Restore.Shoots σ p a R β α μ E d T W γ S H idx) :
    PrefixShots σ p a R β α μ E d T W γ S H idx := by
  obtain ⟨out,ho,hx⟩ := h
  exact ⟨out,ho,fun N hN => ⟨out,fun _ _ => rfl,hx N hN⟩⟩

theorem prefix_center (h : ∀ m < M, trial m = out m) (S H : ℕ → ℝ) (hj : j ≤ M) :
    Damping.Waits.middle S H trial j = Damping.Waits.middle S H out j := by
  cases M with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hj; simp [Damping.Waits.middle,Damping.Waits.nodeStart]
  | succ m => exact Stage.middle_congr (M := m) (fun _ hi => h _ (Nat.lt_succ_of_le hi)) S H hj

theorem prefix_generation (h : ∀ m < M, trial m = out m)
    (hj : j < Damping.Waits.middle S H trial M) :
    nodeGen S H trial j = nodeGen S H out j := by
  cases M with
  | zero => simp [Damping.Waits.middle,Damping.Waits.nodeStart] at hj
  | succ m =>
    exact Stage.nodeGen_congr (M := m) (fun _ hi => h _ (Nat.lt_succ_of_le hi)) hj.le

private def noSteps (β : ℝ) (ω δ : Label → ℝ) : Join.Chain β ω δ 0 where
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

structure ChainBounds (a R d T L α E μ : ℝ) (U S H : ℕ → ℝ) (out : ℕ → ℕ)
    (N : ℕ) {ω δ : Label → ℝ} {n : ℕ} (C : Join.Chain β ω δ n) : Prop where
  initial : 0 < N → C.level 0 0 = E
  durations : ∀ s < n, C.D s ∈ Set.Icc d T
  units : ∀ s < n, C.L s = Damping.Waits.freq R a (nodeGen S H out s)
  windows : ∀ s < n, C.Profile L (radius a R U S H out s) s
  passive_nodes : ∀ m < 4*N, ∀ s ∈ Finset.Ico (Damping.Waits.middle S H out m)
      (Damping.Waits.middle S H out (m+1)), ∀ i ∈ C.I, i ∉ activeAt m →
      amp (C.x s i 0) (C.v s i 0) ≤ Damping.Waits.cutoff α S i.1
  prepared : ∀ i : Label, 1 ≤ i.1 → i ≠ (1,Letter.F) → i ∈ C.I →
    C.x 0 i 0 ^ 2 + C.v 0 i 0 ^ 2 ≤ (4 * Real.exp (-μ * H (i.1-1))) ^ 2
  labels : C.I = support (4*N)

theorem PrefixShots.chains {idx : Modes} (h : PrefixShots σ p a R β α μ E d T W γ S H idx)
    (hw : Schedule a R U S H) (ht : total a R U H ≤ 1)
    (hβ : 0 < β) (hβ' : β ≤ L) (hl : 1 ≤ L*β) (he : E ≤ L)
    (hL : a ≤ L) (hA : 0 ≤ A) (hR : A ≤ R) (h₁ : A*a ≤ L) (h₂ : (A*a)^2 ≤ L)
    (hpos : ∀ i, 0 < carrier idx i)
    (hf : ∀ i, carrier idx i ≤ A * Damping.Waits.freq R a i.1)
    (hδ : ∀ i, 0 ≤ Real.sqrt β * γ (carrier idx i) ∧
      Real.sqrt β * γ (carrier idx i) ≤ carrier idx i ∧
      Real.sqrt β * γ (carrier idx i) ≤ U i.1)
    (hc : SmallMoment a R α L T S) :
    ∃ out, Allowed S H W out ∧
      ∃ C : ∀ N, Join.Chain β (carrier idx) (drag β γ idx) (Join.boundary S H out N),
        ∀ N, ChainBounds a R d T L α E μ U S H out N (C N) := by
  obtain ⟨out,ho,hs⟩ := h
  let ω := carrier idx
  let δ := drag β γ idx
  have hω (l : Label) : 0 < ω l := hpos l
  have h (N : ℕ) : ∃ C : Join.Chain β ω δ (Join.boundary S H out N),
      ChainBounds a R d T L α E μ U S H out N C := by
    by_cases hn : 0 < N
    · obtain ⟨trial,hmatch,tag,⟨y⟩⟩ := hs N hn
      let c : Clock σ p (4*N) := ⟨tag,S,H,trial⟩
      have hpos : ∀ l ∈ support (4*N), 0 < ω l := fun l _ => hω l
      have hcN : Join.boundary S H out N = c.N :=
        (Damping.Waits.middle_four S H out N).symm.trans (prefix_center hmatch S H le_rfl).symm
      rw [hcN]
      refine ⟨y.chain hw hpos, fun _ => y.level_zero hw hpos (by omega),y.duration,?_,?_,?_,?_,rfl⟩
      · intro s hsn
        rw [← prefix_generation hmatch (show s < Damping.Waits.middle S H trial (4*N) from hsn)]
        rfl
      · intro s hsn
        rw [radius,← prefix_generation hmatch
          (show s < Damping.Waits.middle S H trial (4*N) from hsn)]
        refine y.profile hw hpos ht hβ hβ' hl he hL hA hR h₁ h₂ ?_ ?_ hc hsn
        · intro l _
          change |ω l| ≤ _
          rw [abs_of_pos (hω l)]
          exact hf l
        · intro l _
          change 0 ≤ δ l ∧ δ l ≤ |ω l| ∧ δ l ≤ U l.1
          rw [abs_of_pos (hω l)]
          exact hδ l
      · intro m hm s hsm i hi ha
        rw [← prefix_center hmatch S H hm.le,
          ← prefix_center hmatch S H (Nat.succ_le_of_lt hm)] at hsm
        exact y.passive_nodes hw hpos hm hsm i hi ha
      · intro i hi hne hm
        exact y.past.initial y.launch y.equations.agrees hm hi hne
    · obtain rfl := Nat.eq_zero_of_not_pos hn
      rw [Join.boundary_zero]
      exact ⟨noSteps _ _ _,by constructor <;> simp [noSteps,Restore.support]⟩
  choose C hC using h
  exact ⟨out,ho,C,hC⟩

theorem PrefixShots.finite (h : PrefixShots σ p a R β α μ E d T W γ S H idx)
    (hw : Schedule a R U S H) (ht : total a R U H ≤ 1)
    (hβ : 0 < β) (hβ' : β ≤ L) (hl : 1 ≤ L*β) (he : E ≤ L)
    (hL : a ≤ L) (hA : 0 ≤ A) (hR : A ≤ R) (h₁ : A*a ≤ L) (h₂ : (A*a)^2 ≤ L)
    (hf : ∀ i, Kirchhoff.freq (idx i) ≤ A * Damping.Waits.freq R a i.1)
    (hδ : ∀ i, 0 ≤ Real.sqrt β * γ (Kirchhoff.freq (idx i)) ∧
      Real.sqrt β * γ (Kirchhoff.freq (idx i)) ≤ Kirchhoff.freq (idx i) ∧
      Real.sqrt β * γ (Kirchhoff.freq (idx i)) ≤ U i.1)
    (hc : SmallMoment a R α L T S) :
    ∃ out, Allowed S H W out ∧
      ∃ C : Join.Family idx β γ (Join.boundary S H out),
        Join.FiniteEstimates a R d T L α E μ 4 U S H out C := by
  have hω (i : Label) : 0 < Kirchhoff.freq (idx i) := by unfold Kirchhoff.freq; positivity
  obtain ⟨out,ho,C,hC⟩ := h.chains hw ht hβ hβ' hl he hL hA hR h₁ h₂ hω hf hδ hc
  refine ⟨out,ho,C,fun N => (hC N).initial,fun N => (hC N).durations,fun N => (hC N).units,
    fun N => (hC N).windows,fun N => (hC N).passive_nodes,?_⟩
  intro i hi hne
  exact Eventually.of_forall fun N => (hC N).prepared i hi hne

variable {X : ℕ → Type*} {r : HalfStay.Route} {D : ℕ → ℝ} {η : ℝ}
    (ok : ∀ M, (ℕ → ℕ) → X M → Prop)
    (link : ∀ M, (ℕ → ℕ) → X M → ℕ → X (M+1) → Prop)
    (transfer : ∀ M, X M → Label → ℕ → Cascade.Directions.Op)

theorem prefix_shots {idx : Modes} (initial : X 0) (hinit : ok 0 0 initial)
    (advance : ∀ M e x, ok M e x → (∀ j, e j ≤ width K) →
      RoutePass r S H e (transfer M x) K M (reserve η D M) →
      Advance ok link transfer r S H K η D M e x)
    (hshot : ∀ N : ℕ, 0 < N → ∀ e x, ok (4*N) e x →
      ShotAt σ p a R β α μ E d T γ S H idx (4*N) (outgoing S H e)) :
    PrefixShots σ p a R β α μ E d T (width K) γ S H idx := by
  obtain ⟨e,u,x,_,_,he,hu,_⟩ := iterate ok link transfer initial hinit advance
  refine ⟨outgoing S H e,common_allowed S H he,?_⟩
  intro N hn
  obtain ⟨_,hm,_,hok,_⟩ := hu (4*N)
  exact ⟨outgoing S H (u (4*N)),fun m h => congrArg (minimum S H m + ·) (hm m h),
    hshot N hn _ (x (4*N)) hok⟩

end Kirchhoff.Weights.Phase
