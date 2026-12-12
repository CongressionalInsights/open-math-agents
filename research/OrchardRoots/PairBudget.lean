import PencilClusters

/-!
# Budgeting every repeated pair of first marks over all nearby records
-/

namespace OrchardRoots.Grouping
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Partition Trio Marked Key zone past)

variable {S B W : Finset ℝ²} {T U V A : Finset Line} {C m R K : ℕ}
  {x y z : Line → ℝ²} {v : Line → ℝ} {h : ℝ} {l k : Line}

open Recover (Works length)
open Freeze (From contains degree touches)
open Shift (Tests)
open History (Ordered)
variable {r s b : ℕ} {D : Tests (Fin r)}

open History (position position_mono position_inj position_lt)
open Gap (menu step cost inputs Earlier)
open Zone (Good Escape width budget Outside Trapped)
open Gap (index)
variable {d M i g f : ℕ} {F : Tests (Fin i)} {a p q : ℝ²} {ρ t t' : ℝ}
    {E : ℝ² → Finset ℝ²} {Y : Finset ℝ²}

variable {j t₀ n H : ℕ} {N : Finset Line}


def closePairs (T : Finset Line) (v : Line → ℝ) (y : Line → ℝ²) (d : ℕ) :=
  T.biUnion fun p => (T.filter (Close y (index T v y) d p)).image fun q => (p,q)

lemma in_closePairs {p q : Line} : (p,q) ∈ closePairs T v y d ↔
    p ∈ T ∧ q ∈ T ∧ Close y (index T v y) d p q := by
  simp [closePairs]

lemma all_lines (tr : Trio S T y x z) : T.card ≤ S.card^2 := by
  rw [sq, ← card_product]
  apply card_le_card_of_injOn fun l => (x l,z l)
  · exact fun _ e => mem_product.mpr ⟨(tr.first _ e).1,(tr.last _ e).1⟩
  exact fun _ p _ q e => tr.unique p q (congrArg Prod.fst e) (congrArg Prod.snd e)

lemma close_count (tr : Trio S T y x z) (o : Ordered S T h v) (d : ℕ) :
    (closePairs T v y d).card ≤ S.card^2*(2*d) := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (all_lines tr))
  apply card_biUnion_le_card_mul
  intro p _
  have h : T.filter (Close y (index T v y) d p) ⊆
      T.filter fun q => Close y (index T v y) d q p := by
    intro q e
    obtain ⟨i,j⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨i,j.flip⟩
  exact card_image_le.trans ((card_le_card h).trans
    (nearby (unique tr o Subset.rfl) Subset.rfl d p))

def uses (T : Finset Line) (v : Line → ℝ) (y x : Line → ℝ²)
    (d : ℕ) (a b : ℝ²) :=
  (closePairs T v y d).filter fun w => x w.1 = a ∧ x w.2 = b

lemma uses_flip (T : Finset Line) (v : Line → ℝ) (y x : Line → ℝ²)
    (d : ℕ) (a b : ℝ²) :
    (uses T v y x d a b).card ≤ (uses T v y x d b a).card := by
  apply card_le_card_of_injOn Prod.swap _ (Prod.swap_injective.injOn)
  rintro ⟨l,k⟩ w
  obtain ⟨e,p,q⟩ := mem_filter.mp w
  obtain ⟨i,j,g⟩ := in_closePairs.mp e
  exact mem_filter.mpr ⟨in_closePairs.mpr ⟨j,i,g.flip⟩,q,p⟩

def frequent (S : Finset ℝ²) (T : Finset Line) (v : Line → ℝ) (y x : Line → ℝ²)
    (d H : ℕ) (a : ℝ²) :=
  S.filter fun b => H ≤ (uses T v y x d a b).card

theorem frequent_budget (tr : Trio S T y x z) (o : Ordered S T h v) (d H : ℕ) :
    H * budget (frequent S T v y x d H) S ≤ S.card^2*(2*d) := by
  let U := closePairs T v y d
  let L := fun a : ℝ² => U.filter fun w => x w.1 = a
  have maps : Set.MapsTo (fun w : Line × Line => x w.1) ↑U ↑S := by
    rintro ⟨p,q⟩ l
    exact (tr.first p (in_closePairs.mp l).1).1
  have one (a) (_ : a ∈ S) :
      H*(frequent S T v y x d H a).card ≤ (L a).card := by
    have two : Set.MapsTo (fun w : Line × Line => x w.2) ↑(L a) ↑S := by
      rintro ⟨p,q⟩ z
      exact (tr.first q (in_closePairs.mp (mem_filter.mp z).1).2.1).1
    refine le_trans ?_ (card_eq_sum_card_fiberwise two).ge
    rw [mul_comm,←smul_eq_mul,←sum_const]
    refine le_trans (b := ∑ b ∈ frequent S T v y x d H a, (uses T v y x d a b).card)
      (sum_le_sum (fun _ e => (mem_filter.mp e).2)) ?_
    refine le_trans (sum_le_sum_of_subset (show frequent S T v y x d H a ⊆ S from
      filter_subset ..)) (sum_le_sum fun b _ => card_le_card ?_)
    intro w e
    obtain ⟨l,k,i⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨l,k⟩,i⟩
  unfold Zone.budget
  rw [mul_sum]
  exact (sum_le_sum one).trans ((card_eq_sum_card_fiberwise maps).ge.trans (close_count tr o d))

end
end OrchardRoots.Grouping

#print axioms OrchardRoots.Grouping.close_count
#print axioms OrchardRoots.Grouping.uses_flip
#print axioms OrchardRoots.Grouping.frequent_budget
