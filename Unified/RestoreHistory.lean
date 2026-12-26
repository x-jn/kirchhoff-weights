module

public import Unified.RetimingHistoryCore
public import Unified.InverseOldSteps
public import Unified.StageSurvey
public import Damping.SparseValid

@[expose] public section

/-!
# The old shot on the comparison window of the extension

The transferred preparation may have been certified with different
auxiliary constants. The old stopped companions give the differential
equation and the energy on the specified interval directly. The event
centers on the old prefix are independent of the appended edge.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Cascade.Trial.Active (Periods)
open Weights.CutReference
open Damping.Sparse (runTrace runTrace_active runTrace_moments FrequencyBox FourthBound)
open Damping.Arcs (IsArc boost ceiling Hit)

variable {p M K W : ℕ} [NeZero p]
    {a f g β E R α μ l T : ℝ} {ω : Label → ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y₀ : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y₀ T₀} {P : CutAssembly.System a f g β E y₀ T₀}
    {X : Four n P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {F G : Periods (S (p := p) (σ := Bool))} {q : Passive.Constants}
    {route : HalfStay.Route} {U τ : ℕ → ℝ} {e : ℕ → ℕ}
    {H d m ψ ν D A L ε : ℝ} {γ : ℝ → ℝ}

local notation "δ₁" => dragOf β ω γ

/-- Restore the common comparison window directly from the solved
segments. This is valid for every prefix, including an empty one. -/
theorem HistoryData.valid {c : Clock Bool p M}
    {y : c.Shot a R β α μ E l T ω δ₁}
    (h : c.HistoryData X b hf F G q route U e K W H d m ψ ν D γ y)
    (hfreq : FrequencyBox a R β A L H ω γ U c.short c.long)
    (h₄ : FourthBound a R α ε c.short) (hε : ε ∈ Set.Icc 0 1)
    (hsmall : H*ε ≤ 1) (hmargin : boost H T * (ceiling H * ε) ≤ 1) :
    (runTrace c β ω γ y.r).Valid a R A L H T ε U c.short c.long c.out c.N := by
  obtain ⟨_,_,hp⟩ := h.stops
  have hw (s : ℕ) (hs : s < c.N) :
      IsArc (support M) β (fun i => ω i / c.unit a R s) (c.drag a R δ₁ s)
        (y.r.x s) (y.r.v s) (Set.Icc 0 T) ∧
      Damping.Arcs.energy (support M) β (y.r.x s) (y.r.v s) 0 ≤ H := by
    obtain ⟨k,i,j,rfl,hj⟩ := c.locate hs
    obtain ⟨_,_,_,_,ht,_⟩ := hp k i j hj
    have hb := ht.actual
    rw [passive_union] at hb
    exact ⟨hb.sol,hb.initial⟩
  have hm := runTrace_moments y.launch y.equations.agrees y.small h₄
  refine ⟨fun s _ => hfreq.at_node (cl := c) s,fun _ hs => runTrace_active hs,?_,
    fun s hs => ⟨(y.stop.duration hs).1.le,(y.duration s hs).2⟩,
    fun s hs => (hw s hs).1,fun s hs => (hw s hs).2,fun s hs => (hm s hs).1,
    fun s hs => (hm s (Nat.lt_of_succ_lt hs)).2 hs,hε.2,hsmall,hmargin,hε.1⟩
  intro j _
  change (activeAt (c.owner j)).card ≤ 3
  rw [active_card]
  split <;> decide

variable {c : Clock Bool p (M+1)}
    {y : c.before.Shot a R β α μ E l T ω (dragOf β ω γ)}

theorem HistoryData.prior_hit
    (h : c.before.HistoryData X b hf F G q route U e K W H d m ψ ν D γ y)
    (hτ : c.Centers P b hf τ) (s : ℕ) (hs : s < c.center M) :
    Hit T (τ s) d 1 m (ω (c.omitted (s+1)) / c.unit a R s)
      (y.r.x s (c.omitted (s+1))) (y.r.v s (c.omitted (s+1))) (y.r.D s) := by
  obtain ⟨τ',ht,hp⟩ := h.stops
  obtain ⟨k,i,j,rfl,hj⟩ := c.before.locate (show s < c.before.N from hs)
  obtain ⟨_,_,_,_,hu,_⟩ := hp k i j hj
  have he : τ' (c.before.stamp k i) = τ (c.before.stamp k i) := by
    rw [← c.prefix_stamp k i]
    exact hτ.prior_eq (e := k.castSucc) (i := i) (j := j) ht k.isLt hj
  rw [← he]
  exact (segment_of_stopped hj hu).stop

/-- Both the readings and the event conditions refer to the same
old solution and use precisely the constants of the extension. -/
theorem HistoryData.earlier
    (h : c.before.HistoryData X b hf F G q route U e K W H d m ψ ν D γ y)
    (hτ : c.Centers P b hf τ)
    (hfreq : FrequencyBox a R β A L H ω γ U c.short c.long)
    (h₄ : FourthBound a R α ε c.short) (hε : ε ∈ Set.Icc 0 1)
    (hsmall : H*ε ≤ 1) (hmargin : boost H T * (ceiling H * ε) ≤ 1) :
    c.EarlierShot a R α μ β E l T H T d m ω γ U 1 τ
      (fun i j => c.before.state β y.ε y.z j i)
      (c.before.cost a R δ₁ y.r) (runTrace c.before β ω γ y.r) := by
  intro _
  exact ⟨y,rfl,rfl,rfl,⟨A,L,ε,h.valid hfreq h₄ hε hsmall hmargin⟩,
    fun _ _ => congrFun h.sign _,h.prior_hit (c := c) hτ⟩

theorem EarlierShot.empty {σ : Type} (c : Clock σ p (0+1))
    (X : Label → ℕ → Directions.Pair) (loss : ℕ → ℝ) (G : Damping.Transfer.Modal.Trace Label) :
    c.EarlierShot a R α μ β E l T H T d m ω γ U 1 τ X loss G :=
  fun h => (Nat.lt_irrefl 0 h).elim

omit [NeZero p] in
theorem previous_charge {σ : Type} (c : Clock σ p (M+1)) (r : Run) :
    c.traceCharge a R (runTrace c.before β ω γ r) = c.before.cost a R δ₁ r := rfl

omit [NeZero p] in
theorem initial_charge {σ : Type} (c : Clock σ p (0+1)) :
    c.traceCharge a R (runTrace c.before β ω γ ⟨0,0,0,0⟩) = 0 := by
  funext j
  simp [traceCharge,runTrace,Damping.Arcs.loss]

end Kirchhoff.Unified.Stage.Restore.Clock
