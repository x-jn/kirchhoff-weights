module

public import Weights.FactorsChain

@[expose] public section

/-!
# Distinguished marks of the two-frequency cascade

The tests at the actual switch endpoints are identities for the physical
route, including the incoming use of an endpoint of a previous edge.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.Factors Cascade.PassiveRoute Cascade.MarkTemplates

variable {p K : ℕ} [NeZero p] {a f g lo hi β E : ℝ}
  {y : Key → Pair} {T : Key → ℝ} {V : Set Key}
  {P : CutAssembly.System a f g β E y T} {z : Param p}

theorem itinerary_trace (H : Chosen (piecesOf P) a f g lo hi K z)
    (i : Label) (m : ℕ) (d : Bool) :
    |Elliptic.tr ((itinerary P (factors z)).U i (m+d.toNat))| =
      markTrace a β y T d (edgeData a f g (factors z) m) (localFreq a f g (factors z) m i) := by
  let b := factors z
  let n := 2*m+d.toNat
  have hn : n/2 = m := by cases d <;> simp [n]; omega
  have hm : halfMark n = m+d.toNat := by cases d <;> simp [n,halfMark] <;> omega
  have hd : decide (n%2=0) = !d := by cases d <;> simp [n]
  have hc := congrArg HalfStay.Data.U ((path_joined P (zero_lt_one.trans H.grows) b).data
    (fun k => H.regular () k) f g b i n)
  change (itinerary P b).U i (halfMark n) =
    ((path P b (n/2)).data (decide (n%2=0)) (localFreq a f g b (n/2) i)).U at hc
  rw [hn,hm,hd] at hc
  have hr : (path P b m).Regular := H.regular () m
  rw [hc, Piece.data]
  simp only [PassiveTransfer.euclidean_trace (hr.mark_continuous (!d)) (hr.period_pos (!d)).le]
  exact markTrace_pieces (fun _ : Unit => CutAssembly.w P) (fun _ => CutAssembly.L P)
    (fun _ => CutAssembly.R P) () d _ _

theorem trace_zero (H : Chosen (piecesOf P) a f g lo hi K z)
    (i : Label) (j : ℕ) (d : Bool) :
    |Elliptic.tr ((itinerary P (factors z)).U i (4*j+d.toNat))| =
      markTrace a β y T d (Profile.template a f g 0 (Profile.factors (factors z) j))
        (localFreq a f g (factors z) (4*j) i) := by
  rw [itinerary_trace H, edge_zero (zero_lt_one.trans H.grows)]

theorem trace_two (H : Chosen (piecesOf P) a f g lo hi K z)
    (i : Label) (j : ℕ) (d : Bool) :
    |Elliptic.tr ((itinerary P (factors z)).U i (4*j+2+d.toNat))| =
      markTrace a β y T d (Profile.template a f g 2 (Profile.factors (factors z) j))
        (localFreq a f g (factors z) (4*j+2) i) := by
  rw [itinerary_trace H, edge_two (zero_lt_one.trans H.grows)]

theorem CutBox.special (B : CutBox P V lo hi)
    (H : Chosen (piecesOf P) a f g lo hi K z) (j : ℕ) :
    let r := itinerary P (factors z)
    r.H (j+1,.F) (4*j) ∧ r.H (j,.F) (4*j+1) ∧
    r.H (j+1,.G) (4*j+2) ∧ r.H (j,.G) (4*j+3) ∧
    r.H (j+1,.G) (4*j) ∧ r.H (j+1,.G) (4*j+1) ∧
    |Elliptic.tr (r.U (j,.F) (4*j+2))| < 2 := by
  have ha := zero_lt_one.trans H.grows
  have ht := B.traces _ (quad_mem (fun i => Set.Ioo_subset_Icc_self (H.box_mem i)) j)
  have hn (d : Letter) := Profile.localFreq_next ha f g (factors z) (4*j) d
  have ho (d : Letter) := Profile.localFreq_now ha f g (factors z) (4*j) d
  have hn' (d : Letter) := Profile.localFreq_next ha f g (factors z) (4*j+2) d
  have ho' (d : Letter) := Profile.localFreq_now ha f g (factors z) (4*j+2) d
  simp only [show 4*j/4 = j by omega, show (4*j+2)/4 = j by omega] at hn ho hn' ho'
  dsimp only [HalfStay.Route.H]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · apply lt_of_lt_of_eq _ (trace_zero H _ j false).symm
    rw [hn]
    exact ht.newF
  · apply lt_of_lt_of_eq _ (trace_zero H _ j true).symm
    rw [ho]
    exact ht.oldF
  · apply lt_of_lt_of_eq _ (trace_two H _ j false).symm
    rw [hn']
    exact ht.newG
  · apply lt_of_lt_of_eq _ (trace_two H _ j true).symm
    rw [ho']
    exact ht.oldG
  · apply lt_of_lt_of_eq _ (trace_zero H _ j false).symm
    rw [hn]
    exact ht.left
  · apply lt_of_lt_of_eq _ (trace_zero H _ j true).symm
    rw [hn]
    exact ht.right
  · apply lt_of_eq_of_lt (trace_two H _ j false)
    rw [ho']
    exact ht.elliptic

end Kirchhoff.Weights.Coupled
