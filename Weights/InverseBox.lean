module

public import Weights.InverseStep
public import Kirchhoff.Cascade.Brouwer

@[expose] public section

/-!
# The finite product of active, passive and energy coordinates

The two readings of a middle are separate slots subject to linear
equalities. Each passive side includes the endpoint where it is read
as the active pair. Energies are indexed chronologically, so a middle
carries only one energy. Compactness and convexity hold for arbitrary
centers, including different active model values at the junction.

The compactness argument adapts Kirchhoff.Cascade.Trial.Data by
Jianuo Xu, from x-jn/kirchhoff-gevrey at
ce2beb3e420baa4b9fc26f1520cacfe27ef0c743.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse Metric

variable {K : Type} {S : K → Type} [∀ k, Fintype (S k)] {M N : ℕ}
    {m : Layout K (Fin M)} {I : ∀ k, S k} {J : Type} {D : J → Type}

abbrev Passive {J : Type} (D : J → Type) := ∀ i, D i → Plane
abbrev Energy (N : ℕ) := Fin (N+1) → ℝ

abbrev Path (m : Layout K (Fin M)) (S : K → Type) (D : J → Type) (N : ℕ) :=
  m.States S × Passive D × Energy N

/-- Model and radii for the three inequalities of the trial set. -/
structure TrialBox (m : Layout K (Fin M)) (I : ∀ k, S k) (D : J → Type) (N : ℕ) where
  α : ℝ
  w : Fin M → ℤ → ℝ
  radius : ℝ
  Y₀ : m.States S
  Z₀ : Passive D
  E₀ : Energy N
  E : ℝ
  rad : ∀ i, D i → ℝ
  step : ∀ i, D i → ℝ
  energyRad : Energy N
  bound : ∀ i, D i
  active : J → m.States S →L[ℝ] Plane

namespace TrialBox

variable (b : TrialBox m I D N)

def PassiveBounds (Y : m.States S) (Z : Passive D) : Prop :=
  (∀ i u, ‖Z i u‖ ≤ b.rad i u) ∧
  (∀ i u, ‖Z i u-b.Z₀ i u‖ ≤ b.step i u) ∧
  ∀ i, b.active i Y = Z i (b.bound i)

def EnergyBounds (T : Energy N) : Prop :=
  (∀ n, ‖T n-b.E₀ n‖ ≤ b.energyRad n) ∧ T 0 = b.E

def box : Set (Path m S D N) :=
  {x | NodeBound m I b.α b.w (x.1-b.Y₀) b.radius ∧ Joined m I x.1 ∧
    b.PassiveBounds x.1 x.2.1 ∧ b.EnergyBounds x.2.2}

omit [∀ k, Fintype (S k)] in
private theorem y_continuous (e : Fin M) (i : Times m e) (j : S (m.kind e)) :
    Continuous (fun x : Path m S D N => x.1 e i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp
    ((continuous_apply e).comp continuous_fst))

omit [∀ k, Fintype (S k)] in
private theorem z_continuous (i : J) (u : D i) :
    Continuous (fun x : Path m S D N => x.2.1 i u) :=
  (continuous_apply u).comp ((continuous_apply i).comp continuous_snd.fst)

omit [∀ k, Fintype (S k)] in
private theorem t_continuous (n : Fin (N+1)) :
    Continuous (fun x : Path m S D N => x.2.2 n) :=
  (continuous_apply n).comp continuous_snd.snd

omit [∀ k, Fintype (S k)] in
theorem closed : IsClosed b.box := by
  simp only [box,NodeBound,Joined,PassiveBounds,EnergyBounds,Pi.sub_apply,
    Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun e => isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le ((y_continuous e i j).sub continuous_const).norm continuous_const
  · exact isClosed_iInter fun e => isClosed_iInter fun f => isClosed_iInter fun _ =>
      isClosed_eq (y_continuous e _ _) (y_continuous f _ _)
  · refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun i => isClosed_iInter fun u =>
        isClosed_le (z_continuous i u).norm continuous_const
    · exact isClosed_iInter fun i => isClosed_iInter fun u =>
        isClosed_le ((z_continuous i u).sub continuous_const).norm continuous_const
    · exact isClosed_iInter fun i => isClosed_eq ((b.active i).continuous.comp continuous_fst)
        (z_continuous i (b.bound i))
  · exact IsClosed.inter (isClosed_iInter fun n =>
      isClosed_le ((t_continuous n).sub continuous_const).norm continuous_const)
      (isClosed_eq (t_continuous 0) continuous_const)

omit [∀ k, Fintype (S k)] in
theorem compact : IsCompact b.box := by
  have hy : IsCompact {Y : m.States S | ∀ e i j,
      Y e i j ∈ closedBall (b.Y₀ e i j) (width m I b.α b.w e i.val j * b.radius)} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ =>
      isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hz : IsCompact {Z : Passive D | ∀ i u, Z i u ∈ closedBall 0 (b.rad i u)} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have ht : IsCompact {T : Energy N | ∀ n, T n ∈ closedBall (b.E₀ n) (b.energyRad n)} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  apply (hy.prod (hz.prod ht)).of_isClosed_subset b.closed
  intro x hx
  refine ⟨fun e i j => ?_,fun i u => ?_,fun n => ?_⟩
  · rw [mem_closedBall,dist_eq_norm]
    exact hx.1 e i j
  · rw [mem_closedBall,dist_zero_right]
    exact hx.2.2.1.1 i u
  · rw [mem_closedBall,dist_eq_norm]
    exact hx.2.2.2.1 n

private theorem mix {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x y z : V} {r a c : ℝ} (hx : ‖x-z‖ ≤ r) (hy : ‖y-z‖ ≤ r)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (he : a+c=1) :
    ‖a • x + c • y - z‖ ≤ r := by
  simp only [← dist_eq_norm,← mem_closedBall] at *
  exact convex_closedBall z r hx hy ha hc he

omit [∀ k, Fintype (S k)] in
theorem convex : Convex ℝ b.box := by
  intro x hx y hy a c ha hc he
  refine ⟨fun e i j => ?_,fun e f hf => ?_,⟨fun i u => ?_,fun i u => ?_,fun i => ?_⟩,
    fun n => ?_,?_⟩
  · exact mix (x := x.1 e i j) (y := y.1 e i j) (z := b.Y₀ e i j)
      (hx.1 e i j) (hy.1 e i j) ha hc he
  · change a • x.1 e _ _ + c • y.1 e _ _ = a • x.1 f _ _ + c • y.1 f _ _
    rw [hx.2.1 e f hf,hy.2.1 e f hf]
  · have h := mix (x := x.2.1 i u) (y := y.2.1 i u) (z := (0 : Plane)) (r := b.rad i u)
      (by simpa only [sub_zero] using hx.2.2.1.1 i u)
      (by simpa only [sub_zero] using hy.2.2.1.1 i u) ha hc he
    rw [sub_zero] at h
    exact h
  · exact mix (hx.2.2.1.2.1 i u) (hy.2.2.1.2.1 i u) ha hc he
  · change b.active i (a • x.1 + c • y.1) =
      a • x.2.1 i (b.bound i) + c • y.2.1 i (b.bound i)
    rw [map_add,map_smul,map_smul,hx.2.2.1.2.2 i,hy.2.2.1.2.2 i]
  · exact mix (hx.2.2.2.1 n) (hy.2.2.2.1 n) ha hc he
  · change a • x.2.2 0 + c • y.2.2 0 = b.E
    rw [hx.2.2.2.2,hy.2.2.2.2,← add_smul,he,one_smul]

variable [Fintype J] [∀ i, Fintype (D i)]

/-- Coupling requires continuity only on the actual box. -/
theorem fixed_point (hne : b.box.Nonempty)
    {Y : b.box → m.States S} {Z : b.box → Passive D} {T : b.box → Energy N}
    (hy : Continuous Y) (hz : Continuous Z) (ht : Continuous T)
    (ha : ∀ t, NodeBound m I b.α b.w (Y t-b.Y₀) b.radius)
    (hj : ∀ t, Joined m I (Y t)) (hp : ∀ t, b.PassiveBounds (Y t) (Z t))
    (he : ∀ t, b.EnergyBounds (T t)) :
    ∃ t : b.box, Y t = t.val.1 ∧ Z t = t.val.2.1 ∧ T t = t.val.2.2 := by
  let f : b.box → b.box := fun t => ⟨(Y t,Z t,T t),ha t,hj t,hp t,he t⟩
  have hf : Continuous f := (hy.prodMk (hz.prodMk ht)).subtype_mk _
  obtain ⟨t,h⟩ := Cascade.brouwer_fixed_point_subtype b.compact b.convex hne hf
  have h' : (Y t,Z t,T t) = t.val := congrArg Subtype.val h
  exact ⟨t,congrArg Prod.fst h',congrArg (fun x => x.2.1) h',congrArg (fun x => x.2.2) h'⟩

end TrialBox
end Kirchhoff.Weights.Inverse
