module

public import Unified.RestoreRun
public import Unified.BootstrapRoles
public import Unified.BootstrapMoments

@[expose] public section

/-!
# Passive labels and changes of role in the physical readings

The two incident sections use different passive sets, but their
parameters are computed from the very same physical state. This
applies to every matching trial before imposing any dynamics.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore

open Cascade Cascade.EdgeTypes
open Cascade.UniformInverse (first last)
open Damping.Arcs Damping.Waits
open Finset

def passive (M m : ℕ) : Finset Label := support M \ activeAt m

theorem passive_card (A : Finset Label) (k : ℕ) :
    (A.filter (fun i => i.1 = k)).card ≤ 2 := by
  have hs : A.filter (fun i => i.1 = k) ⊆ ({k} : Finset ℕ) ×ˢ (univ : Finset Letter) := by
    intro i hi
    exact mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp hi).2, mem_univ _⟩
  exact (card_le_card hs).trans (by simp)

theorem loss_of_role {M m n : ℕ} (h : n = m+1) :
    (passive M m \ passive M n) ⊆ supportAt (n+1) ∧
    (passive M n \ passive M m) ⊆ supportAt m := by
  subst n
  constructor <;> intro l hl <;>
    simp only [passive,mem_sdiff,activeAt,mem_union] at hl <;> tauto

namespace Clock

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)
    {a R β α : ℝ} {ω δ : Label → ℝ} {ε : ℕ → ℝ} {z : c.Path} {r : Run}

theorem passive_at (e : Fin M) (i : c.Time e) {l : Label} (hl : l ∈ passive M e.val) :
    ∃ (b : c.Slot) (u : b.Local c.N), c.slotLabel b = l ∧ b.index u = c.stamp e i := by
  obtain ⟨hl,ha⟩ := mem_sdiff.mp hl
  rw [mem_active_iff] at ha
  by_cases he : e.val < introEdge l
  · obtain ⟨b,hb,hbl⟩ := c.past_slot hl (by unfold introEdge at he; omega)
    have hi : c.stamp e i ≤ b.inner := by
      rw [c.past_inner b hb, hbl]
      exact (c.stamp_mem e i).2.trans (c.strict.monotone he)
    obtain ⟨u,hu⟩ := b.index_surjective (c.stamp_le e i) (by simpa [hb] using hi)
    exact ⟨b,u,hbl,hu⟩
  · have hf : removeEdge l < e.val := by omega
    obtain ⟨b,hb,hbl⟩ := c.future_slot (hf.trans e.isLt)
    have hi : b.inner ≤ c.stamp e i := by
      rw [c.future_inner b hb, hbl]
      exact (c.strict.monotone hf).trans (c.stamp_mem e i).1
    obtain ⟨u,hu⟩ := b.index_surjective (c.stamp_le e i) (by simpa [hb] using hi)
    exact ⟨b,u,hbl,hu⟩

def Small (α : ℝ) (z : c.Path) : Prop :=
  ∀ b : c.Slot, ∀ u : b.Local c.N, ‖z.2.1 b u‖ ≤ cutoff α c.short (c.slotLabel b).1

theorem small_box {B : c.Box} (t : B.box)
    (hr : ∀ b : c.Slot, ∀ u : b.Local c.N, B.rad b u = cutoff α c.short (c.slotLabel b).1) :
    c.Small α t.val := fun b u => (t.property.2.2.1.1 b u).trans_eq (hr b u)

def posAt (β : ℝ) (ε : ℕ → ℝ) (z : c.Path) (s : ℕ) (l : Label) (_ : ℝ) : ℝ :=
  (c.state β ε z s l).1
def velAt (β : ℝ) (ε : ℕ → ℝ) (z : c.Path) (s : ℕ) (l : Label) (_ : ℝ) : ℝ :=
  (c.state β ε z s l).2

def parameters (β : ℝ) (ε : ℕ → ℝ) (z : c.Path) : Bootstrap.Parameters c.m (ℝ × ℝ) :=
  fun e i => parameter (support M) (passive M e.val) β (c.posAt β ε z (c.stamp e i))
    (c.velAt β ε z (c.stamp e i)) 0

theorem passive_small (β : ℝ) (ε : ℕ → ℝ) (hz : c.Matches z) (h : c.Small α z)
    (e : Fin M) (i : c.Time e) :
    Bootstrap.PassiveSmall (passive M e.val) Prod.fst α c.short
      (c.posAt β ε z (c.stamp e i)) (c.velAt β ε z (c.stamp e i)) 0 := by
  refine ⟨passive_card _ , ?_⟩
  intro l hl
  obtain ⟨b,u,rfl,hu⟩ := c.passive_at e i hl
  change ‖c.state β ε z (c.stamp e i) (c.slotLabel b)‖ ≤ _
  rw [← hu, c.state_passive _ _ hz]
  exact h b u

theorem passive_start (h : c.Launched a R β ω δ ε z r) (hz : c.Matches z) (hsmall : c.Small α z)
    {s m : ℕ} (hm : m < M) (hs : s ∈ Ico (c.center m) (c.center (m+1))) :
    Bootstrap.PassiveSmall (passive M m) Prod.fst α c.short (r.x s) (r.v s) 0 := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hs
  have hn : s < c.N := hu.trans_le (c.strict.monotone hm)
  obtain ⟨e,i,j,rfl,hij⟩ := c.locate hn
  have he : e.val = m := (c.owner_eq (c.stamp_mem e i).1 (c.stamp_lt hij)).symm.trans
    (c.owner_eq hl hu)
  subst m
  refine ⟨passive_card _, ?_⟩
  intro l hp
  rw [amp, (h _ hn).2 l (mem_sdiff.mp hp).1]
  exact (c.passive_small β ε hz hsmall e i).2 l hp

theorem external_of_change (β : ℝ) (ε : ℕ → ℝ) (hz : c.Matches z)
    (e : Fin M) (i : c.Time e) {l : Label}
    (ha : l ∈ activeAt e.val) (hn : l ∉ supportAt (c.mark (c.stamp e i))) :
    ∃ j : c.Axis e, j ≠ I _ ∧ c.state β ε z (c.stamp e i) l = z.1 e i j := by
  obtain ⟨j,hj⟩ := c.label_covers e i ha (fun he => hn (he.symm ▸ low_support _))
  refine ⟨j, ?_, hj ▸ c.state_active β ε hz e i j⟩
  intro hi
  subst j
  have he := (kept_internal p c.tag e.val (side i.val)).symm.trans hj
  rw [← c.mark_stamp] at he
  exact hn (he ▸ high_support _)

theorem roles (ε : ℕ → ℝ) (hz : c.Matches z) (hβ : 0 ≤ β) {Z : ℝ}
    (hZ : ∀ e i, (c.parameters β ε z e i).1 ≤ Z) :
    Bootstrap.RoleChange Label c.m I z.1 (c.parameters β ε z) Z := by
  intro e f hef
  let s := c.center f.val
  have he : c.stamp e (last _ _) = s := by rw [stamp_last,← hef]
  have hf : c.stamp f (first _ _) = s := c.stamp_first f
  have h₁ := hZ e (last _ _)
  have h₂ := hZ f (first _ _)
  simp only [parameters, he, hf] at h₁ h₂
  refine ⟨support M, passive M e.val, passive M f.val, c.posAt β ε z s, c.velAt β ε z s,
    β, 0, hβ, h₁,h₂, ?_,?_, ?_,?_, ?_,?_⟩
  · rw [parameters, he]
  · rw [parameters, hf]
  · exact (card_le_card (loss_of_role (M := M) hef).1).trans_eq (support_card _)
  · exact (card_le_card (loss_of_role (M := M) hef).2).trans_eq (support_card _)
  · intro l hl
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hl
    obtain ⟨h0,h1⟩ := mem_sdiff.mp hl
    have ha : l ∈ activeAt f.val := by
      by_contra hh
      exact hn (mem_sdiff.mpr ⟨h0,hh⟩)
    have h2 : l ∉ supportAt (c.mark (c.stamp f (first _ _))) := by
      rw [stamp_first, mark_center, hef]
      exact fun h => h1 (mem_union.mpr (.inr h))
    have hr := c.external_of_change β ε hz f (first _ _) ha h2
    rw [hf] at hr
    exact hr
  · intro l hl
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hl
    obtain ⟨h0,h1⟩ := mem_sdiff.mp hl
    have ha : l ∈ activeAt e.val := by
      by_contra hh
      exact hn (mem_sdiff.mpr ⟨h0,hh⟩)
    have h2 : l ∉ supportAt (c.mark (c.stamp e (last _ _))) := by
      rw [stamp_last, mark_center, ← hef]
      exact fun h => h1 (mem_union.mpr (.inl h))
    have hr := c.external_of_change β ε hz e (last _ _) ha h2
    rw [he] at hr
    exact hr

end Clock
end Kirchhoff.Unified.Stage.Restore

namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Damping.Arcs

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)
    {a R β α Z : ℝ} {ω δ : Label → ℝ} {ε : ℕ → ℝ} {z : c.Path} {r : Run}

/-- The two parameters can be computed from the chart without using
the omitted velocity. Only the common total energy is needed. -/
theorem parameters_chart (e : Fin M) (i : c.Time e)
    (hε : |ε (c.stamp e i)| = 1) (hm : 0 ≤ c.margin β z (c.stamp e i)) :
    c.parameters β ε z e i = Bootstrap.localParameter β (c.energyAt z (c.stamp e i))
      (∑ l ∈ passive M e.val, (c.chart z (c.stamp e i) l).1 ^ 2)
      (∑ l ∈ passive M e.val, (c.chart z (c.stamp e i) l).2 ^ 2) := by
  let s := c.stamp e i
  have ho : c.omitted s ∈ activeAt e.val := by
    rw [omitted, show s = c.stamp e i from rfl, mark_stamp]
    exact low_mem _ _
  have he : energy (support M) β (c.posAt β ε z s) (c.velAt β ε z s) 0 = c.energyAt z s :=
    sectionPair_energy (active_subset e.isLt ho) hε hm (fun _ _ => rfl)
  have hr (l : Label) (hl : l ∈ passive M e.val) :
      c.state β ε z s l = c.chart z s l :=
    sectionPair_other (fun h => (Finset.mem_sdiff.mp hl).2 (h.symm ▸ ho))
  have hx : mass (passive M e.val) (c.posAt β ε z s) 0 =
      ∑ l ∈ passive M e.val, (c.chart z s l).1 ^ 2 :=
    Finset.sum_congr rfl fun l hl => congrArg (fun y => y.1 ^ 2) (hr l hl)
  have hv : mass (passive M e.val) (c.velAt β ε z s) 0 =
      ∑ l ∈ passive M e.val, (c.chart z s l).2 ^ 2 :=
    Finset.sum_congr rfl fun l hl => congrArg (fun y => y.2 ^ 2) (hr l hl)
  rw [parameters, parameter, stiffness, activeEnergy, he,hx,hv]
  rfl

theorem roles_of_moment (ε : ℕ → ℝ) (hz : c.Matches z) (hβ : 0 ≤ β) (a R : ℝ)
    (hm : ∀ e (i : c.Time e), Bootstrap.PhaseMoment (passive M e.val) Prod.fst a R 0
      (c.posAt β ε z (c.stamp e i)) (c.velAt β ε z (c.stamp e i)) 0 ≤ Z) :
    Bootstrap.RoleChange Label c.m I z.1 (c.parameters β ε z) (β+Z) := by
  apply c.roles ε hz hβ
  intro e i
  exact add_le_add le_rfl ((Bootstrap.mass_le_zero_moment _ _ a R _ _ _).1.trans (hm e i))

theorem parameter_eq_of_pairs {s : ℕ} {x v : Label → ℝ → ℝ} {t : ℝ}
    (e : Fin M) (i : c.Time e) (hi : c.stamp e i = s)
    (hr : ∀ l ∈ support M, (x l t,v l t) = c.state β ε z s l) :
    c.parameters β ε z e i = parameter (support M) (passive M e.val) β x v t := by
  have hmass (A : Finset Label) (hA : A ⊆ support M) :
      mass A (c.posAt β ε z s) 0 = mass A x t ∧
      mass A (c.velAt β ε z s) 0 = mass A v t := by
    constructor
    · exact Finset.sum_congr rfl fun l hl => congrArg (fun y => y.1 ^ 2) (hr l (hA hl)).symm
    · exact Finset.sum_congr rfl fun l hl => congrArg (fun y => y.2 ^ 2) (hr l (hA hl)).symm
  obtain ⟨hx,hv⟩ := hmass (support M) (Finset.Subset.refl _)
  obtain ⟨hx',hv'⟩ := hmass (passive M e.val) Finset.sdiff_subset
  simp only [parameters,hi,parameter,stiffness,activeEnergy,energy,hx,hv,hx',hv']

end Kirchhoff.Unified.Stage.Restore.Clock
