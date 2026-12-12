import RobustPrediction

/-!
# Witnesses for one mark from the same coordinate of earlier marks
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S : Finset ℝ²} {T U D : Finset Line} {p : ℝ²} {L M : Line} {h : ℝ}
variable {v : Line → ℝ} {m k r R C B : ℕ}
variable {y x z : Line → ℝ²} {E : Finset (ℝ² × ℝ²)}

open MvPolynomial
variable {F : Model r} {w : Fin r → ℚ} {c d : Line → Bool} {a : Finset ℝ²}

variable {q : ℝ²} {b : Bool}

/-- One of the two original coordinates, read at every input point. -/
def readAt (b : Bool) (p : ℝ²) := Balance.coord (chart p) b

structure Route (S : Finset ℝ²) (T : Finset Line) (v : Line → ℝ) (m : ℕ)
    (F : Model r) (w : Fin r → ℚ) (b : Bool) (q : ℝ²) (L : Line)
    (p : ℝ²) (W : Finset Line) (x : Line → ℝ²) : Prop where
  target : q ∈ S ∧ q ∈ L
  origin : p ∈ S ∧ p ∈ L ∧ q ≠ p
  size : W.card < r
  old : W ⊆ past T v m p L
  marks : ∀ M ∈ W, x M ∈ S ∧ x M ∈ M ∧ x M ≠ p
  predicts : readAt b q ∈ rule F w (W.image (readAt b ∘ x))

def supply (S : Finset ℝ²) (T : Finset Line) (v : Line → ℝ) (m : ℕ)
    (F : Model r) (w : Fin r → ℚ) (b : Bool) (q : ℝ²) (A : Finset ℝ²) :=
  T.filter fun L => ∃ p W x, Route S T v m F w b q L p W x ∧ Disjoint (W.image x) A

def Ready (S : Finset ℝ²) (T : Finset Line) (v : Line → ℝ) (m C B : ℕ)
    (F : Model r) (w : Fin r → ℚ) (q : ℝ²) : Prop :=
  ∀ b A, A.card ≤ B → S.card ≤ C*(supply S T v m F w b q A).card

lemma supply_of_able (py : Marked S T y) (px : Marked S T x) (ne : ∀ l ∈ T, x l ≠ y l)
    (l : L ∈ T) (u : Able T v m E y x (fun _ => b) F w L) {A : Finset ℝ²}
    (ban : ∀ p ∈ A, (x L,p) ∈ E) : L ∈ supply S T v m F w b (x L) A := by
  obtain ⟨W,n,good,pr⟩ := u
  have old (M) (h : M ∈ W) := (good _ h).1
  refine mem_filter.mpr ⟨l,y L,W,x,
    ⟨px _ l,⟨(py _ l).1,(py _ l).2,ne _ l⟩,n,fun {_} => old _,?_,pr⟩,?_⟩
  · intro M h
    have t := (mem_filter.mp (old M h)).1
    rw [← (good M h).2.1]
    exact ⟨(px M t).1,(px M t).2,ne M t⟩
  refine disjoint_left.mpr ?_
  intro Q h k
  obtain ⟨M,i,rfl⟩ := mem_image.mp h
  exact (good M i).2.2 (ban _ k)

variable {W : Finset Line}

lemma Route.outside (t : Route S T v m F w b q L p W x)
    (sub : ∀ l ∈ T, l ∈ four S) (l : L ∈ T) (i : M ∈ W) : x M ∉ L := by
  intro e
  obtain ⟨ma,mp,k,_⟩ := mem_filter.mp (t.old i)
  obtain ⟨_,m,n⟩ := t.marks _ i
  have a := (line_through (sub _ ma) m mp n).symm.trans
    (line_through (sub _ l) e t.origin.2.1 n)
  exact k.ne (congrArg v a)

lemma Route.distinct (t : Route S T v m F w b q L p W x)
    (sub : ∀ l ∈ T, l ∈ four S) : Set.InjOn x (↑W) := by
  intro M i G j e
  obtain ⟨u,a,_⟩ := mem_filter.mp (t.old i)
  obtain ⟨s,d,_⟩ := mem_filter.mp (t.old j)
  obtain ⟨_,l,n⟩ := t.marks _ i
  exact (line_through (sub _ u) l a n).symm.trans
    (by rw [e];exact line_through (sub _ s) (t.marks _ j).2.1 d (t.marks _ j).2.2)

end
end OrchardRoots.History

#print axioms OrchardRoots.History.supply_of_able
#print axioms OrchardRoots.History.Route.outside
#print axioms OrchardRoots.History.Route.distinct
