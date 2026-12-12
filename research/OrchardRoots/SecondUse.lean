import ActualSupply

/-!
# Choosing one prediction that avoids all the labels already used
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

structure Record where
  L : Line
  p : ℝ²
  W : Finset Line
  x : Line → ℝ²
  deriving Inhabited

variable {e : Record}

def Valid (S : Finset ℝ²) (T : Finset Line) (v : Line → ℝ) (m : ℕ)
    (F : Model r) (w : Fin r → ℚ) (b : Bool) (q : ℝ²) (e : Record) :=
  e.L ∈ T ∧ Route S T v m F w b q e.L e.p e.W e.x

def ids (e : Record) := insert e.L e.W
def footprint (S : Finset ℝ²) (e : Record) :=
  (ids e).biUnion fun M => S.filter fun p => p ∈ M
def used (S : Finset ℝ²) (q : ℝ²) (e : Record) :=
  (S.filter fun p => p ∈ e.L ∧ p ≠ q) ∪ e.W.image e.x

lemma Valid.footprint_bound (g : Valid S T v m F w b q e) (sub : ∀ l ∈ T, l ∈ four S) :
    (footprint S e).card ≤ 4*r := by
  have h (M) (j : M ∈ ids e) : (S.filter fun p => p ∈ M).card ≤ 4 := by
    apply le_of_eq
    apply four_points
    apply sub
    rcases mem_insert.mp j with rfl|l
    · exact g.1
    exact (mem_filter.mp (g.2.old l)).1
  have c : (ids e).card ≤ r :=
    (card_insert_le ..).trans g.2.size
  exact card_biUnion_le.trans ((sum_le_sum h).trans (by
    rw [sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ c))

lemma used_subset (g : Valid S T v m F w b q e) : used S q e ⊆ footprint S e := by
  intro z h
  rcases mem_union.mp h with u|u
  · obtain ⟨a,d,_⟩ := mem_filter.mp u
    exact mem_biUnion.mpr ⟨e.L,mem_insert_self ..,mem_filter.mpr ⟨a,d⟩⟩
  obtain ⟨M,k,rfl⟩ := mem_image.mp u
  obtain ⟨a,d,_⟩ := g.2.marks M k
  exact mem_biUnion.mpr ⟨M,mem_insert_of_mem k,mem_filter.mpr ⟨a,d⟩⟩

lemma id_disjoint {d : Record} (g : Valid S T v m F w b q e)
    (s : Disjoint (used S q e) (footprint S d)) : Disjoint (ids e) (ids d) := by
  refine disjoint_left.mpr ?_
  intro M h j
  rcases mem_insert.mp h with rfl|k
  · obtain ⟨a,b,n⟩ := g.2.origin
    exact disjoint_left.mp s
      (mem_union_left _ (mem_filter.mpr ⟨a,b,n.symm⟩))
      (mem_biUnion.mpr ⟨e.L,j,mem_filter.mpr ⟨a,b⟩⟩)
  obtain ⟨a,d,_⟩ := g.2.marks _ k
  exact disjoint_left.mp s (mem_union_right _ (mem_image_of_mem _ k))
    (mem_biUnion.mpr ⟨M,j,mem_filter.mpr ⟨a,d⟩⟩)

theorem new_record (sub : ∀ l ∈ T, l ∈ four S)
    (g : Ready S T v m C B F w q) (big : C*B < S.card)
    (A : Finset ℝ²) (small : A.card ≤ B) (b : Bool) :
    ∃ e, Valid S T v m F w b q e ∧ Disjoint (used S q e) A := by
  let U := supply S T v m F w b q A
  have many : B < U.card :=
    Nat.lt_of_mul_lt_mul_left (big.trans_le (g b A small))
  have hU (l) (h : l ∈ U) := mem_filter.mp h
  have add (l) (h : l ∈ U) : q ∈ l := by
    obtain ⟨_,p,W,x,t,_⟩ := hU _ h
    exact t.target.2
  have clean := lost_at (U := U) (fun l h => sub l (hU l h).1) (notMem_erase q A)
  have card : (U.filter fun l => q ∈ l).card = U.card := congrArg card (filter_true_of_mem add)
  have d := card_erase_le (a := q) (s := A)
  have pos : 0 < ((U.filter (free (A.erase q))).filter fun l => q ∈ l).card := by omega
  obtain ⟨l,h⟩ := card_pos.mp pos
  obtain ⟨u,c⟩ := mem_filter.mp (mem_filter.mp h).1
  obtain ⟨m,p,W,x,t,i⟩ := hU l u
  refine ⟨⟨l,p,W,x⟩,⟨m,t⟩,disjoint_union_left.mpr ⟨?_,i⟩⟩
  refine disjoint_left.mpr ?_
  intro z a d
  obtain ⟨_,b,n⟩ := mem_filter.mp a
  exact c z (mem_erase.mpr ⟨n,d⟩) b

end
end OrchardRoots.History

#print axioms OrchardRoots.History.new_record
#print axioms OrchardRoots.History.id_disjoint
