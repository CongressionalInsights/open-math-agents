import OppositePencil
import AxisIntersections

/-!
# A line missing the curve at its base has at most the degree many intersections
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I B : Type} {s : Finset I} {p q v w : P} {d n k K : ℕ}
variable {a b c : Axis} {H : Finset Axis} {x z : I → Axis}
variable {F : Curve} {g : Pencil}

def Axis.eqn (a : Axis) : Curve := edge a.base (a.base+a.dir)

lemma Axis.eqn_value (a : Axis) (hp : a.through p) : value a.eqn p = 0 := by
  obtain ⟨h,rfl⟩ := hp
  rw [Axis.eqn,edge_value]
  simp only [wedge,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  ring

lemma Axis.not_base (h : a.good) {t : ℝ} (e : t ≠ 0) :
    a.base + t • a.dir ≠ a.base := by
  intro q
  exact h.1 ((smul_eq_zero.mp (add_left_cancel (q.trans (add_zero a.base).symm))).resolve_left e)

lemma Axis.neq (h : a.good) : a.base ≠ a.base + a.dir := by
  intro e
  exact h.1 (add_left_cancel (e.symm.trans (add_zero a.base).symm))

lemma Axis.finite_on (h : a.good) (off : value F a.base ≠ 0) :
    ∃ T : Finset P, T.card ≤ F.totalDegree ∧
      ∀ p, a.through p → value F p = 0 → p ∈ T := by
  let S := {p : P | a.through p ∧ value F p = 0}
  have few (T : Finset P) (e : ↑T ⊆ S) : T.card ≤ F.totalDegree := by
    have no : ¬a.eqn ∣ F := fun d => off
      (value_of_dvd d (edge_at_left a.base (a.base+a.dir)))
    have bound := Cross.bezout (S := T) (edge_prime (Axis.neq h)).irreducible no
      (fun p hp => a.eqn_value (e hp).1) (fun p hp => (e hp).2)
    simpa only [Axis.eqn,edge_degree (Axis.neq h),one_mul] using bound
  have fs : S.Finite := by
    by_contra bad
    obtain ⟨T,t,m⟩ := Set.Infinite.exists_subset_card_eq bad (F.totalDegree+1)
    have := few T t
    omega
  exact ⟨fs.toFinset,few _ (by simp),fun _ hp e => fs.mem_toFinset.mpr ⟨hp,e⟩⟩

lemma Axis.fill (h : a.good)
    (all : ∀ p, a.through p → p ≠ a.base → value F p = 0) : value F a.base = 0 := by
  by_contra off
  obtain ⟨T,_,t⟩ := Axis.finite_on h off
  have inj : Function.Injective (fun r : ℝ => a.base + r • a.dir) := by
    intro r s e
    apply sub_eq_zero.mp
    have z : (r-s) • a.dir = 0 := by rw [sub_smul,sub_eq_zero.mpr (add_left_cancel e)]
    exact (smul_eq_zero.mp z).resolve_right h.1
  by_cases m : ∃ r : ℝ, a.base + r • a.dir ∉ insert a.base T
  · obtain ⟨r,nr⟩ := m
    obtain ⟨ne,no⟩ := not_or.mp (mt mem_insert.mpr nr)
    exact no (t _ ⟨r,rfl⟩ (all _ ⟨r,rfl⟩ ne))
  push Not at m
  have s := (finite_toSet (insert a.base T)).subset (Set.range_subset_iff.mpr m)
  exact Set.infinite_range_of_injective inj s

theorem transversal (frame : Frame s x z H) (size : H.card ≤ n)
    (ok : ∀ i ∈ s, (x i).good) (good : ∀ i ∈ s, (z i).good)
    (fixed : ∀ i ∈ s, g.carries (x i)) (nz : ∀ i ∈ s, g.atPt (x i).base ≠ 0)
    (outside : ∀ i ∈ s, ¬g.carries (z i)) :
    ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ complexity n ∧
      (CommonZeros F x s ∨ CommonZeros F z s) := by
  obtain ⟨F,m,d,e⟩ := (guided g).alternative aim size frame
    (fun i hi => guided_has (ok i hi) (nz i hi) (fixed i hi))
  refine ⟨F,m,d,e.imp_right ?_⟩
  intro h j hj
  exact Axis.fill (good j hj) fun p on ne =>
    h p (guided_on (good j hj) (outside j hj) (frame.span j hj) on ne)

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.Axis.finite_on
#print axioms OrchardRoots.Track.transversal
