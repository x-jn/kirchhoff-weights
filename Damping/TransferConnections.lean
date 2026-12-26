module

public import Damping.TransferValidity
public import Damping.TransferOffset

@[expose] public section

/-!
# Actual stops and connections at the measured frequencies

The two comparisons share the signed nominal reference at the source
parameter. The frequency perturbation is charged once at each step,
including at the central flight. No reading from the next edge enters
the comparison.
-/

noncomputable section
namespace Damping.Transfer.Modal.Sample

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Old
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Damping.Sparse Metric

variable {p M : ℕ} [NeZero p] {a f g β E R C J D δ T A B₁ L₁ N L V ε : ℝ}
    {U₀ : Set Key} {B : Fin 4 → MarkTemplates.Return}
    {y : Key → MarkTemplates.Pair} {L₀ : Key → ℝ} {m : MovingMarks β E B U₀ y L₀}
    {P : CutAssembly.System a f g β E y L₀} {Z : Four m P} {b : Values p}
    {Q : Set (ℝ × ℝ)} {cl : Clock Bool p M}
    {ω : Kirchhoff.Cascade.Label → ℝ} {γ : ℝ → ℝ} {U : ℕ → ℝ} {Y : Run}

variable (s : Sample cl Z b Q)

local notation "F₀" => runTrace cl β ω γ Y
local notation "v₀" => radius a R U cl.short cl.long cl.out

theorem connection (hc : Calibrated Z δ D C T J)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ)
    (hq : Q ⊆ closedBall (β,E) δ) (hf : 0 < f) (hfg : f < g)
    (hw : ∀ l, |ω l - R * Ω a f g b l| ≤ J)
    (hh : ∀ n, Select.actualQuad a f g ω R n ∈ closedBall (1 : Profile.Quad) δ)
    (hs : ∀ u < cl.N, (s.model δ).AtStep F₀ a R C J T
      (C⁻¹*δ/2) U cl.short cl.long cl.out cl.N u)
    (hv : (F₀).Valid a R B₁ L₁ C T ε U cl.short cl.long cl.out cl.N)
    (hl : ∀ u < cl.N, (s.model δ).deviation u ≤ A * v₀ u)
    (hn : Constants C T (C⁻¹*δ/2) J V N) (hN : N⁻¹ ≤ δ) (hL : N ≤ L)
    (e : Fin M) {i k : cl.Time e} (hi : k.val = i.val+1) :
    let u := cl.stamp e i
    let G := visitPeriod Z (Fin.ofNat 4 e.val) (cl.parameters β 1 s.z e i,
      active (Profile.data (Select.scaled ω R a) e.val)) i.val
    Period.Valid L G ∧
      Period.Close G (Transfer.physical ((F₀).coefficient u) ((F₀).duration u))
        ((J^2 + V*(A+2))*v₀ u) := by
  intro u G
  have hu : u < cl.N := cl.source_lt e hi
  have hsch := (hv.box u hu).schedule
  let d := Fin.ofNat 4 e.val
  let q := cl.parameters β 1 s.z e i
  let r₀ := rates a f g d (Profile.factors b (e.val/4))
  let r₁ : CutAssembly.Rates d := active (Profile.data (Select.scaled ω R a) e.val)
  have hm := hq (s.area e i)
  have h₀ : (q,r₀) ∈ inputs a f g β E d δ := ⟨(q,_),⟨hm,hz (e.val/4)⟩,rfl⟩
  have hact : rates a f g d (Select.actualQuad a f g ω R e.val) = r₁ :=
    congrArg (fun u => (show CutAssembly.Rates d from active (d,u)))
      (congrArg Prod.snd (Select.actual_edge hsch.apos hf hfg hsch.rpos ω e.val)).symm
  have h₁ : (q,r₁) ∈ inputs a f g β E d δ := ⟨(q,_),⟨hm,hh e.val⟩,Prod.ext rfl hact⟩
  refine ⟨(hc.visit_valid hn hN d h₁ i.val).enlarge hn.pos hL,?_⟩
  have he : dist (q,r₁) (q,r₀) ≤ J * v₀ u := by
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,radius,
      Waits.nodeGen_of_edge _ _ _ (cl.stamp_mem e i).1 (cl.stamp_lt hi)]
    exact physical_dist hsch (zero_le_one.trans hc.one) hw _
  have h₂ := hc.time d _ h₁ _ h₀ i.val
  have h₃ := s.nominal_period hc hz hq e hi (hs u hu)
  have h₄ := (hs u hu).track hv hu hc.error hn.align (zero_le_one.trans hn.valid)
  refine (h₂.trans (h₃.symm.trans h₄.symm)).mono ?_
  have h₅ := add_le_add (add_le_add (hl u hu) (le_refl (v₀ u))) (hv.sigma_small hu)
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left he (zero_le_one.trans hc.one))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₅ (zero_le_one.trans hn.valid))))
  exact le_of_eq (by ring)

end Damping.Transfer.Modal.Sample
