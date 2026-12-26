module

public import Unified.ForecastTail
public import Unified.ForecastScale
public import Unified.StagePassiveReady
public import Unified.BootstrapEnergy

@[expose] public section

/-!
# Incoming data from an actual old stage

Only estimates and equations of that stage enter. No conclusion about
a trial on the next stage is used. On each retained passive interval
we start with the given physical solution and the line at removal.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade.Directions Stage Damping.Waits Finset
open Cascade (Label)
open Weights.Phase (travel)
open Weights.Old (length)
open Damping.Extension (update)

variable {a R α β μ E B F C G : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ}
  {K M W : ℕ} {q : Passive.Constants} {t : State Label} {ω : Label → ℝ}
  {γ : ℝ → ℝ} {loss : ℕ → ℝ} {i : Label}

def Removed (q : Passive.Constants) (a R α β g : ℝ)
    (S H : ℕ → ℝ) (p : ℕ → ℕ) (M l : ℕ) (z : Pair) : Prop :=
  let s := middle S H p M
  ∃ (b k : ℕ) (T : ℕ → Op) (D f : ℕ → ℝ) (v : Plane) (x : ℕ → Plane) (y : Pair),
    b ≤ k ∧ k ≤ s ∧
    Passive.FutureData T D f v b k s q.B q.c α (S l) ∧
    ‖v‖ = 1 ∧ ‖y‖ ≤ q.E * cutoff α S l ^ 4 ∧
    asPair.symm y ∈ line (adjugate (travel T b k)) v ∧ x b = asPair.symm y ∧
    (∀ j ∈ Ico b s, x (j+1) = Passive.physical T (exponent a R β g S H p D) j (x j)) ∧
    z = asPair (x s)

structure Input (q : Passive.Constants) (a R α β E G : ℝ) (U S H : ℕ → ℝ)
    (ω : Label → ℝ) (γ : ℝ → ℝ) (p : ℕ → ℕ) (K W M : ℕ)
    (loss : ℕ → ℝ) (t : State Label) : Prop where
  allowed : Allowed S H W p
  energy : t.energy = update E loss (middle S H p M)
  charges : ∀ j < middle S H p M, 0 ≤ loss j ∧ loss j ≤ G * radius a R U S H p j
  small : ∀ i ∈ incomingPassive M, ‖t.z i‖ ≤ sizes α S i
  removed : ∀ i ∈ oldLabels K M, Removed q a R α β (γ (ω i)) S H p M i.1 (t.z i)

theorem Input.energy_estimate (h : Input q a R α β E G U S H ω γ p K W M loss t)
    (hr : Schedule a R U S H) (hG : 0 ≤ G) :
    |t.energy-E| ≤ G * (count W * total a R U H) := by
  have he := Bootstrap.cumulative hr h.allowed hG h.charges E
  rw [h.energy,abs_sub_comm,abs_of_nonneg he.1]
  exact he.2

theorem Input.magnitude (h : Input q a R α β E G U S H ω γ p K W M loss t)
    (hu : Passive.Uniform q a R α μ U S H K W) (hb : EdgeBox a R β B F C U S H ω γ M)
    (hi : i ∈ oldLabels K M) :
    length (t.z i) ≤ 2 * q.E * √(cutoff α S i.1) * cutoff α S i.1 ^ 3 := by
  have ho := old_mem hi
  have hr := hu.clock h.allowed hb.upper (hb.sign i ho) (hb.drag i ho i.1 (hb.hi i ho))
  obtain ⟨b,k,T,D,f,v,x,y,hbk,hks,hf,hv,hy,hl,hb',hstep,hx⟩ := h.removed i hi
  rw [hx]
  exact removed_size hf hr (hu.displacement _) hu.future hbk (hbk.trans hks)
    le_rfl hv hy hl hb' hstep

def empty (E : ℝ) : State Label := ⟨fun _ => 0,E⟩

theorem empty_input (hp : Allowed S H W p) (q : Passive.Constants) (a R α β E G : ℝ)
    (U : ℕ → ℝ) (ω : Label → ℝ) (γ : ℝ → ℝ) (K : ℕ) :
    Input q a R α β E G U S H ω γ p K W 0 (fun _ => 0) (empty E) := by
  refine ⟨hp,?_,?_,?_,?_⟩
  · simp [empty,update,middle,nodeStart]
  · simp [middle,nodeStart]
  · simp [incomingPassive, Restore.support]
  · simp

end Kirchhoff.Unified.Forecast
