module

public import Damping.TransferMeasured
public import Damping.TransferConstants
public import Damping.TransferAnyEdge
public import Damping.TransferPlane

@[expose] public section

/-!
# The same tame path for slow and fast labels

The sums and subproducts below always use the actual clocks. The
periodic references only enter through the two bounds for the long
halves and the common regular family. The outgoing count is arbitrary
in its allowed integer window.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Damping.Arcs Damping.Waits
open Kirchhoff.Unified.Stage (Schedule Allowed radius)
open Kirchhoff.Weights.Old (Period Readings Reference Controlled)
open Kirchhoff.Cascade.Products
open Kirchhoff.Gevrey.Averaging (Admissible)
open Finset Real

variable {ι : Type*} [DecidableEq ι] {Q : Set (ℝ × ℝ)}

/-- Local data at the prescribed states of a trace. -/
structure Trial (F : Trace ι) (X : Guide ι Q) (a R b L C T m J M ε κ : ℝ)
    (U S H : ℕ → ℝ) (p : ℕ → ℕ) (n : ℕ) : Prop where
  valid : F.Valid a R b L C T ε U S H p n
  step : ∀ u < n, X.AtStep F a R C J T m U S H p n u
  floor : ∀ u < n, M⁻¹ ≤ F.duration u
  tame : ∑ u ∈ range n, X.error (radius a R U S H p) u ≤ κ

/-- Exponential approach of the ideal guide on exactly the two long
halves in each generation. All profiles here are undamped. -/
structure Long (F : Trace ι) (X : Guide ι Q) (P : Reference Q)
    (S H : ℕ → ℝ) (p : ℕ → ℕ) (Y r : ℝ) (n : ℕ) : Prop where
  outgoing : ∀ j u, u < n → (layout S H p).start j ≤ u → u < (layout S H p).before j →
    Period.Close (X.period F u (X.source u)) (P.outOrbit j (X.source u))
      (Y*r^((layout S H p).before j-u))
  incoming : ∀ j u, u < n → (layout S H p).after j ≤ u → u < (layout S H p).start (j+1) →
    Period.Close (X.period F u (X.source u)) (P.inOrbit j (X.source u))
      (Y*r^(u-(layout S H p).after j))

variable {F : Trace ι} {X : Guide ι Q} {P : Reference Q}
variable {a R b L C T m J M ε κ B Y r α θ c ω : ℝ}
variable {U S H : ℕ → ℝ} {p : ℕ → ℕ} {n W K u l s t : ℕ}

def Trace.period (F : Trace ι) (u : ℕ) := physical (F.coefficient u) (F.duration u)

def Trace.reduced (F : Trace ι) (a R ω : ℝ) (S H : ℕ → ℝ) (p : ℕ → ℕ) :=
  reducedStep F.period a R ω (Real.sqrt F.base * F.friction ω / ω) S H p

def Trace.plane (F : Trace ι) (a R ω : ℝ) (S H : ℕ → ℝ) (p : ℕ → ℕ) (n : ℕ) :=
  Transfer.plane (F.reduced a R ω S H p) n

namespace Trial

variable (h : Trial F X a R b L C T m J M ε κ U S H p n)
include h

theorem cost :
    ∑ u ∈ range n, (X.readings F a R S H p).weight (radius a R U S H p) u ≤ κ :=
  Guide.tame_weight h.step h.tame

theorem actual (hc : Constants C T m J Y M) (hu : u < n) : Period.Valid M (F.period u) :=
  physical_valid (((h.valid.local_path).arc u hu).control.enlarge hc.bound)
    ⟨h.floor _ hu, (h.valid.times u hu).2.trans hc.stop⟩

theorem local_read (hc : Constants C T m J Y M) (hd : Long F X P S H p Y r n) :
    (X.readings F a R S H p).Local P (layout S H p) (radius a R U S H p) Y M r n :=
  ⟨fun _ hu => h.actual hc hu, fun _ hu => (h.step _ hu).nonneg,
    fun _ hu => h.valid.sigma_small hu,
    fun _ hu => (h.step _ hu).track h.valid hu hc.chart hc.align (zero_le_one.trans hc.valid),
    hd.outgoing, hd.incoming⟩

theorem nonneg (hu : u < n) : 0 ≤ X.error (radius a R U S H p) u := by
  have h₀ := (h.step _ hu).nonneg
  have h₁ := (h.step _ hu).next
  have hv := (h.valid.box _ hu).schedule.radius_pos p u
  unfold Guide.error
  positivity

end Trial

/-- A physical label or any other point in its spectral window. -/
structure Label (a R β B c ω : ℝ) (γ : ℝ → ℝ) (U : ℕ → ℝ) (l : ℕ) : Prop where
  beta : β ≤ 1
  box : 1 ≤ B
  low : 0 < c
  lower : c*freq R a l ≤ ω
  upper : ω ≤ B*freq R a l
  inverse : freq R a l ≤ B*ω
  sign : 0 ≤ γ ω
  ceiling : 1+γ ω ≤ U l

variable {β : ℝ} {γ : ℝ → ℝ}

theorem Label.pos (h : Label a R β B c ω γ U l) (hw : Schedule a R U S H) :
    0 < ω := (mul_pos h.low (freq_pos hw.rpos hw.apos _)).trans_le h.lower

theorem Label.shear (h : Label a R β B c ω γ U l) (hw : Schedule a R U S H)
    (hb : Budget a R α B C T m J Y M r κ U S H W) :
    (Real.sqrt β * γ ω / ω)^2 ≤ (2*M)⁻¹ :=
  shear_ratio_small hw h.beta (zero_le_one.trans h.box) (h.pos hw) h.inverse h.sign h.ceiling hb.shear

namespace Trial

variable (h : Trial F X a R b L C T m J M ε κ U S H p n)
include h

theorem det (hc : Constants C T m J Y M) (hw : Schedule a R U S H)
    (hb : Budget a R α B C T m J Y M r κ U S H W)
    (hi : Label a R F.base B c ω F.friction U l) (u : ℕ) :
    (F.plane a R ω S H p n u).det = 1 :=
  plane_det hc.large (hi.shear hw hb) (fun _ hu => h.actual hc hu) a R ω S H p u

theorem past (hc : Constants C T m J Y M) (hw : Schedule a R U S H) (hp : Allowed S H W p)
    (hb : Budget a R α B C T m J Y M r κ U S H W) (hk : Width a c B M r θ α K)
    (hi : Label a R F.base B c ω F.friction U l) (hl : K < l)
    (hend : t ≤ middle S H p (4*(l-K))) (hst : s ≤ t) (htn : t ≤ n) :
    Controlled (pastConst (2*M) a c * Real.exp (pastConst (2*M) a c * a⁻¹^K * H (l-1)))
      (segment (F.reduced a R ω S H p) s (t-s)) := by
  have hC := zero_le_one.trans hc.one
  have hJ := Guide.chartPrice_nonneg hC (zero_le_one.trans hc.chart_one) hc.time hc.margin
  have he : F.period = modalPeriods (F.path a R U S H p) a R S H p := rfl
  rw [Trace.reduced, he]
  exact tame_past (P := F.path a R U S H p) (E := X.error (radius a R U S H p))
    (γ := F.friction) (β := F.base) hw hp hb.wait hk hC hJ hc.large hc.bound hc.curvature
    h.valid.local_path
    (fun _ hu => (h.valid.times _ hu).2.trans hc.stop) (fun _ hu => h.nonneg hu)
    h.tame hb.jump (fun _ hu => ⟨_, (h.step _ (Nat.lt_of_succ_lt hu)).no_reset h.valid hu hc.chart⟩)
    hi.beta hi.low (zero_le_one.trans hi.box) hi.inverse hi.lower hi.sign hi.ceiling hb.shear
    hl hend hst htn

theorem future (hc : Constants C T m J Y M) (hw : Schedule a R U S H) (hp : Allowed S H W p)
    (hb : Budget a R α B C T m J Y M r κ U S H W) (hk : Width a c B M r θ α K)
    (hi : Label a R F.base B c ω F.friction U l)
    (hθ : θ < 1) (hS : ∀ j, S (j+1) ≤ a^θ * S j) (hα : 0 < α)
    (hr : 0 ≤ r) (hr' : r < 1) (hd : Long F X P S H p Y r n) (hP : P.Regular Y)
    (hs : middle S H p (4*(l+K+1)) ≤ s) (hst : s ≤ t) (htn : t ≤ n) :
    let T := F.reduced a R ω S H p
    let d := physicalLoss F.period a R (Real.sqrt F.base * F.friction ω) S H p
    let D := cutoff α S l ^ (-(1/4) : ℝ)
    Controlled D (segment T s (t-s)) ∧
    ‖segment (withLoss T d) s (t-s)‖ ≤ D ∧
      ∀ z, Kirchhoff.Weights.Old.length (segment (withLoss T d) s (t-s) z) ≤
        D * Kirchhoff.Weights.Old.length z := by
  have he : F.period = (X.readings F a R S H p).arc := rfl
  dsimp only [Trace.reduced]
  rw [he]
  exact tame_future (X := X.readings F a R S H p) (γ := F.friction) (β := F.base)
    hw hθ hS hp hb.wait (h.local_read hc hd) hP hc.valid hc.period hc.high hr hr'
    h.cost hb.drift hi.beta (zero_le_one.trans hi.box) (hi.pos hw) hi.inverse hi.upper hi.sign
    hi.ceiling hb.shear hα hk.slow_only hk.future hb.start hs hst htn

end Trial
end Damping.Transfer.Modal
