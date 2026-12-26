module

public import Unified.BootstrapOrbitScale
public import Unified.BootstrapCalm
public import Unified.InverseReference
public import Unified.InverseIdealClock
public import Damping.TransferSteps

@[expose] public section

/-!
# The modal guide of a physical orbit

The sum of all deviations and all parameter changes is taken on
the actual orbit, with zero shift of the model parameters.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates Cascade.UniformInverse
open Restore Metric Weights.CutReference Damping.Sparse Damping.Transfer.Modal

variable {p M W K : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E R α A F H T d ν D ψ η L η₀ ε J κ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T₀ : Key → ℝ}
    {n : MovingMarks β E B V y T₀} {P : CutAssembly.System a f g β E y T₀}
    {X : Four n P} {b : Values p} {hf : ∀ v, (P v).b.frame = CutFrame.frame v}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {U τ : ℕ → ℝ} {z : c.Path}
    {r : Restore.Run} {Y : Unit → Restore.Run}


theorem variation_nonneg (ha : 0 < a) (hβ : 0 < β) (hA : 0 ≤ A) (hT : 0 ≤ T) (E : ℝ) :
    0 ≤ variation a β E A T := by
  have h := control_pos ha hβ hA E
  unfold variation Damping.Arcs.driftFactor Damping.Arcs.ceiling
  positivity

theorem Dynamics.sample_steps
    (h : Dynamics c a R α β E A T U ω (dragOf β ω γ) 1 z r)
    (hs : OrbitScale a R α β E A T η ψ L D W U c.short c.long)
    (hp : Allowed c.short c.long W c.out)
    (hr : Ready a R α U c.short c.long K)
    (ht : TameScale a R α η₀ β L D (variation a β E A T) 0 κ W U c.short c.long)
    (hc : Calibrated X η₀ L H T J)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 η₀)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hsub : η ≤ η₀) (hd : J*η ≤ d/4)
    (hk : Tiny H T J (H⁻¹*η₀/2) η₀ d κ)
    (ho : ∀ l, |ω l - R * Ω a f g b l| ≤ J)
    (hD : 0 ≤ D)
    (hext : ExternalSize (signedTable c.m b X hf) I η₀ L (closedBall (β,E) η))
    (hτ : c.Centers P b hf τ)
    (hpass : c.Passage a R β ω (dragOf β ω γ) 1 (fun _ => T) τ (fun _ => d) (fun _ => ν)
      (fun _ : Unit => z) Y)
    (hm : ∀ s < c.N, η₀^2/2 ≤ c.margin β z s)
    (hv : (runTrace c β ω γ (Y ())).Valid a R A F H T ε U c.short c.long c.out c.N)
    (hy : bound c a R α β U 1 z (signedTable c.m b X hf) D) :
    ∃ s : Sample c X b (closedBall (β,E) η), s.z = z ∧
      (∀ j < c.N, (s.model η₀).AtStep (runTrace c β ω γ (Y ())) a R H J T
        (H⁻¹*η₀/2) U c.short c.long c.out c.N j) ∧
      ∀ j < c.N, (s.model η₀).deviation j ≤ D * radius a R U c.short c.long c.out j := by
  have h₀ := hs.physical
  obtain ⟨_,hQ,_,hδ⟩ := h.estimates h₀ hp
  have hq (e) (i : c.Time e) :=
    closedBall_subset_closedBall (min_le_left η (openingGap ψ L)) (hQ e i)
  have hV := variation_nonneg h₀.apos h₀.beta h₀.coefficient hs.time E
  have hsum := ht.small hr hp h₀.beta.le hη' hs.regular hD hV le_rfl h.equations.agrees hext
    hδ (fun _ _ => by rw [dist_self,mul_zero]) hq hy
  let s : Sample c X b (closedBall (β,E) η) :=
    ⟨hf,z,h.equations.agrees,mem_closedBall_self hη,hq⟩
  refine ⟨s,rfl,?_,?_⟩
  · exact s.steps hc hz (closedBall_subset_closedBall hsub)
      (fun _ hq => (mul_le_mul_of_nonneg_left (mem_closedBall.mp hq) (zero_le_one.trans hc.one)).trans hd)
      hk ho hm hsum (hpass.launch ()) hv
      (timer_eq c hf hc.room h₀.apos hz hτ) (hpass.hit ())
  · intro j hj
    obtain ⟨e,i,k,rfl,hk⟩ := c.locate hj
    rw [mul_comm]
    refine (s.deviations e i k hk).1.trans ?_
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (h₀.radius_pos ..).le hD)).mpr
    intro l
    exact (hy e i l).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (h₀.radius_pos ..).le (Profile.weight_le hs.rate _ _ _)) hD)

end Kirchhoff.Unified.Stage.Bootstrap
