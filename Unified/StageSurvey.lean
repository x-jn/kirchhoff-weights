module

public import Unified.StageMeasurements
public import Unified.StageOldShot
public import Unified.StageAppended

@[expose] public section

/-!
# Observing one and the same launched path in both updates

The previous path only enters at indices strictly below the cut. In
particular the initial step does not require a shot of length zero.
The previous hit is retained with its gate, since a different choice
of gates for the same two stops need not control intermediate trials.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions Damping.Arcs Damping.Waits Finset
open Damping.Transfer.Modal (relative)
open Damping.Sparse (runTrace)
open Loss (Leading modelGap)
open Bootstrap (ShiftReady)
open Forecast (Prediction sizes Data)

variable {σ : Type} {p M K W f : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {g : Forecast.Start} {X : Label → ℕ → Pair}
    {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Pair}
    {a R α μ β m E H T ν w C P η A L D r d ξ ψ : ℝ}
    {V ε τ loss : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {κ : Loss.Compact} {q : Loss.Input} {q₀ : Forecast.Parameter}
    {t : (c.forecastBox g X φ a R α μ κ.leading q.J E V K loss).box}
    {y : Run}

def EarlierShot (c : Clock σ p (M+1)) (a R α μ β E d₀ T' H T w ν : ℝ)
    (ω : Label → ℝ) (γ : ℝ → ℝ) (V ε τ : ℕ → ℝ)
    (X : Label → ℕ → Pair) (loss : ℕ → ℝ) (G : Damping.Transfer.Modal.Trace Label) : Prop :=
  0 < M → ∃ o : c.before.Shot a R β α μ E d₀ T' ω (dragOf β ω γ),
    X = (fun l j => c.before.state β o.ε o.z j l) ∧
    loss = c.before.cost a R (dragOf β ω γ) o.r ∧ G = runTrace c.before β ω γ o.r ∧
    (∃ B L ψ, G.Valid a R B L H T ψ V c.short c.long c.out (c.center M)) ∧
    (∀ s < c.center M, o.ε s = ε s) ∧
    ∀ s < c.center M, Hit T (τ s) w (ε (s+1)) ν (ω (c.omitted (s+1)) / c.unit a R s)
      (o.r.x s (c.omitted (s+1))) (o.r.v s (c.omitted (s+1))) (o.r.D s)

theorem survey {G : Damping.Transfer.Modal.Trace Label} {d₀ T' : ℝ}
    (hprevious : c.EarlierShot a R α μ β E d₀ T' H T w ν ω γ V ε τ X loss G)
    (v : (runTrace c β ω γ y).Valid a R A L H T ψ V c.short c.long c.out c.N)
    (hl : c.Launched a R β ω (dragOf β ω γ) ε t.val y)
    (ht : c.Stopped a R ω ε y)
    (hr : Ready a R α V c.short c.long K)
    (hμ : 0 < μ) (h₀ : Leading κ C P η)
    (hD : C * (q.J + P + (κ.radius a μ + 1)) ≤ q.D)
    (hC : Loss.New.ReturnGains H T m ν 1 C) (hm' : 0 < m)
    (hp : Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) q₀ D r d ξ (sizes α c.short))
    (hw : Allowed c.short c.long W c.out) (hdata : Data g.b D r (sizes α c.short))
    (hb : g.b = Forecast.edge a R β ω γ K M)
    (ha : a ≤ 6*κ.U) (hu : D ≤ κ.U^2) (hT : D ≤ κ.T) (hc : ceiling H ≤ D)
    (hf : factor D D * H ≤ κ.U) (hstop : T ≤ D)
    (hx : Models (c := c) (c.forecastBox g X φ a R α μ κ.leading q.J E V K loss)
      (g.samples c X E loss) α K)
    (hq : ∀ l, 2*cutoff α c.short l ^ ((1:ℝ)/4) ≤ 1)
    (hd : ShiftReady a R α β V c.short c.long)
    (hε : ∀ s < c.N, |ε s| = 1) (hm : ∀ s < c.N, m^2 ≤ c.margin β t.val s)
    (hh : ∀ s < c.N, Hit T (τ s) w (ε (s+1)) ν (ω (c.omitted (s+1)) / c.unit a R s)
      (y.x s (c.omitted (s+1))) (y.v s (c.omitted (s+1))) (y.D s))
    (hreg : ∀ s ∈ Ico (c.center M) c.N,
      (c.forecastOrbit g s).Regular D ∧ (c.forecastOrbit g s).active ⊆ activeAt M)
    (hfar : ∀ s ∈ Ico (c.center M) c.N,
      modelGap μ f s < η → Nonempty (c.Periodic g φ a R μ H T m ν w P ω ε τ f s))
    (hL : 1 ≤ q.L) (hloss : |lossLip H T m ν| ≤ q.L)
    (hdur : |durationLip H T m ν| ≤ q.L) (hred : |reducedLip H T m ν| ≤ q.L) :
    c.Measurements g κ q a R α μ V K f (runTrace c β ω γ y) G := by
  constructor
  · intro s hs
    have hM : 0 < M := c.strict.lt_iff_lt.mp (c.center_zero.trans_lt (Nat.zero_lt_of_lt hs))
    have hn : s < c.N := hs.trans_le (c.strict.monotone (Nat.le_succ M))
    obtain ⟨o, rfl, rfl, rfl, ⟨_,_,_,hv⟩, he, hh'⟩ := hprevious hM
    obtain ⟨x⟩ := old_data o (t := t) (T₀ := fun _ => T) (τ := τ)
      (ν := fun _ => ν) (w := fun _ => w) hl hr hs (hε s hn) (he s hs) hm' (hm s hn)
      (fun i hi => (hv.box s hs).pos i hi) hL hloss hdur hred (hh s hn) (hh' s hs)
    exact OldData.sample v hv hs x
  · intro s hs
    have hn := (mem_Ico.mp hs).2
    exact appended_reading (t := t) v hl ht hr hμ h₀ hD hC hm' hp hw hdata hb ha hu hT
      hc hf hstop hx hq hd hs (hε s hn) ((sq_nonneg _).trans (hm s hn)) (hh s hn)
      (hreg s hs) (hfar s hs)

end Kirchhoff.Unified.Stage.Restore.Clock
