module

public import Unified.ArcLemma
public import Damping.ArcsOutputs

@[expose] public section

/-!
# Direct comparison of arbitrary finite supports

The passive inputs are only read on their own support. We can use
the initial values of the actual solutions, which are already zero
off their respective supports, to compare on the union. The band on
the union follows from the two given bands. No auxiliary support or
compatibility of the unused input entries is required.
-/

noncomputable section

namespace Damping.Arcs

variable {ι : Type*} [DecidableEq ι] {I J K A B B' : Finset ι}
  {β H T r E E' σ τ u κ ν t s : ℝ} {W L ρ d η : ι → ℝ}
  {P Q x v y w : ι → ℝ → ℝ}

private theorem cover {F : ι → Prop} (hk : K ⊆ I ∪ J)
    (h : ∀ i ∈ I, F i) (h' : ∀ i ∈ J, F i) : ∀ i ∈ K, F i :=
  fun i hi => (Finset.mem_union.mp (hk hi)).elim (h i) (h' i)

theorem Window.covered (h : Window I β H T r W ρ d) (h' : Window J β H T r W ρ d)
    (hk : K ⊆ I ∪ J) : Window K β H T r W ρ d :=
  ⟨h.one,h.time,h.scale,h.beta,h.upper,h.lower,
    cover hk h.weight h'.weight,cover hk h.freq h'.freq,cover hk h.square h'.square,
    cover hk h.damp h'.damp,cover hk h.shear h'.shear,cover hk h.small h'.small⟩

theorem Scale.covered (h : Scale I H r W ρ d L) (h' : Scale J H r W ρ d L)
    (hk : K ⊆ I ∪ J) : Scale K H r W ρ d L :=
  ⟨cover hk h.one h'.one,cover hk h.square h'.square,
    cover hk h.freq h'.freq,cover hk h.damp h'.damp⟩

theorem Band.union (p : Band B A β H T r W L ρ d η)
    (p' : Band B' A β H T r W L ρ d η) :
    Band (B ∪ B') A β H T r W L ρ d η := by
  have hk : (B ∪ B') ∪ A ⊆ (B ∪ A) ∪ (B' ∪ A) := by
    intro i hi
    simp only [Finset.mem_union] at hi ⊢
    exact hi.elim (fun h => h.elim (fun h => Or.inl (Or.inl h))
      (fun h => Or.inr (Or.inl h))) (fun h => Or.inl (Or.inr h))
  have hd : Disjoint (B ∪ B') A :=
    Finset.disjoint_left.mpr fun _ hi => (Finset.mem_union.mp hi).elim
      (fun h => Finset.disjoint_left.mp p.disjoint h)
      (fun h => Finset.disjoint_left.mp p'.disjoint h)
  have hb := Finset.Subset.refl (B ∪ B')
  exact ⟨hd,p.card,p.window.covered p'.window hk,p.weight.covered p'.weight hk,
    p.active,p.zero,cover hb p.lower p'.lower,p.approx,
    cover hb p.slow p'.slow,p.ideal,p.square⟩

theorem StoppedAt.self_input {i l : A} {z : Kirchhoff.Modal.Mark.Chart ↥A}
    (h : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l z t s) :
    StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η x v x v y w i l z t s := by
  obtain ⟨hx,hv⟩ := fixed_masses h.fixed
  refine ⟨⟨h.actual,h.ideal,fun _ _ => ⟨rfl,rfl⟩,?_,h.model⟩,h.hit,h.refHit⟩
  rw [hx,hv]
  exact h.lift

end Damping.Arcs

namespace Kirchhoff.Unified.Arc

open Damping.Arcs

variable {ι : Type*} [DecidableEq ι] {A B B' : Finset ι}
  {β E E' E'' H T m ν u a K C δ r σ τ κ t s S t' s' S' D : ℝ}
  {W L ρ d η : ι → ℝ} {P Q P' Q' f g x v y w Y U X V y' w' Y' U' : ι → ℝ → ℝ}
  {i l : A} {z z' b : Modal.Mark.Chart ↥A}

theorem Input.self_input
    (p : Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l z b)
    (q : StoppedAt B A β H T r E E' σ τ u κ ν W ρ d η P Q x v y w i l z t s) :
    Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η x v f g i l z b :=
  ⟨p.band,⟨p.near.rate,p.near.energy,
    (fixed_quadratic q.fixed (fun n => W n ^ 2)).trans_le p.near.moment,
    p.near.active⟩,p.ref,p.sign,p.lower⟩

theorem Uniform.compare_steps (h : Uniform β E H T m ν u a K C δ)
    (p : Input B A β E E' H T m ν u a δ r σ τ κ W L ρ d η P Q f g i l z b)
    (p' : Input B' A β E E'' H T m ν u a δ r σ τ κ W L ρ d η P' Q' f g i l z' b)
    (q : Step B A β E E' H T r σ τ u κ ν C W ρ d η P Q x v y w Y U i l z t s S)
    (q' : Step B' A β E E'' H T r σ τ u κ ν C W ρ d η P' Q' X V y' w' Y' U' i l z' t' s' S')
    (hD : 0 ≤ D) (hd : ∀ j, j ≠ i → ‖z j - z' j‖ ≤ D) :
    Twin ((B ∪ B') ∪ A) (B ∪ B') A β T r C
      (D + |E'-E''| + distance (B ∪ B') L x v X V) ρ d x v X V t t' := by
  have hb := p.band.union p'.band
  exact h.compare_union (p.self_input q.stopped) (p'.self_input q'.stopped)
    q.stopped.self_input q'.stopped.self_input hb
    (pad_passive Finset.subset_union_left hb.disjoint q.support)
    (pad_passive Finset.subset_union_right hb.disjoint q'.support)
    q.support q'.support hD hd

end Kirchhoff.Unified.Arc
