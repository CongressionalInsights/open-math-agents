import Mathlib

/-! A nonzero bilinear form on two independently evaluated function spaces
has a finite zero budget. Specialization to polynomial codes covers the
nine independent cubic coordinates on the parametrized curve (t,t³). -/
namespace TwoHit
open Finset
open scoped Classical Polynomial

noncomputable def linearValue {X I : Type*} [Fintype I] (f : X → I → ℝ)
    (c : I → ℝ) (x : X) : ℝ := ∑ i, c i * f x i

theorem tensor_budget {X Y I J : Type*} [Fintype I] [Fintype J]
    (A : Finset X) (B : Finset Y) (E : Finset (X × Y)) (inside : E ⊆ A ×ˢ B)
    (f : X → I → ℝ) (g : Y → J → ℝ) (u v : ℕ)
    (left : ∀ c : I → ℝ, c ≠ 0 → (A.filter fun x => linearValue f c x = 0).card ≤ u)
    (right : ∀ c : J → ℝ, c ≠ 0 → (B.filter fun y => linearValue g c y = 0).card ≤ v)
    (M : I → J → ℝ) (nonzero : M ≠ 0)
    (zeros : ∀ e ∈ E, linearValue g (fun j => linearValue f (fun i => M i j) e.1) e.2 = 0) :
    E.card ≤ u*B.card + A.card*v := by
  classical
  obtain ⟨i,j,h⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra! no
    exact nonzero (funext fun i => funext (no i))
  have col : (fun i => M i j) ≠ 0 := fun z => h (congrFun z i)
  let row (x : X) (j : J) := linearValue f (fun i => M i j) x
  let D := A.filter fun x => row x = 0
  have small : D.card ≤ u := by
    apply (card_le_card ?_).trans (left _ col)
    intro x hx
    obtain ⟨ha,eq⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨ha,congrFun eq j⟩
  let hits (x : X) := if row x = 0 then ∅ else B.filter fun y => linearValue g (row x) y = 0
  have per (x : X) : (hits x).card ≤ v := by
    by_cases hx : row x = 0
    · simp [hits,hx]
    · simpa only [hits,if_neg hx] using right _ hx
  have cover : E ⊆ D ×ˢ B ∪ A.biUnion (fun x => {x} ×ˢ hits x) := by
    intro e he
    obtain ⟨a,b⟩ := mem_product.mp (inside he)
    by_cases hx : row e.1 = 0
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨a,hx⟩,b⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨e.1,a,mem_product.mpr
        ⟨mem_singleton_self _,by simpa only [hits,if_neg hx,mem_filter] using And.intro b (zeros e he)⟩⟩)
  have rows : (A.biUnion fun x => {x} ×ˢ hits x).card ≤ A.card*v := calc
    _ ≤ ∑ x ∈ A, ({x} ×ˢ hits x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ A,v := sum_le_sum (fun x _ => by simpa using per x)
    _ = _ := by simp
  refine (card_le_card cover).trans ((card_union_le ..).trans ?_)
  rw [card_product]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ small) rows

theorem sparse_poly_budget {I : Type*} [Fintype I] (d : ℕ) (k : I → ℕ) (inj : Function.Injective k)
    (bound : ∀ i, k i ≤ d) (A : Finset ℝ) (c : I → ℝ) (hn : c ≠ 0) :
    (A.filter fun t => linearValue (fun z i => z^(k i)) c t = 0).card ≤ d := by
  classical
  let P : Polynomial ℝ := ∑ i, Polynomial.monomial (k i) (c i)
  have coeff (i : I) : P.coeff (k i) = c i := by
    simp only [P,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,inj.eq_iff]
    simp
  have nz : P ≠ 0 := by
    intro h
    apply hn
    funext i
    simpa [h] using (coeff i).symm
  have deg : P.natDegree ≤ d := Polynomial.natDegree_sum_le_of_forall_le _ _
    (fun i _ => (Polynomial.natDegree_monomial_le ..).trans (bound i))
  apply (Polynomial.card_le_degree_of_subset_roots ?_).trans deg
  intro t ht
  apply (Polynomial.mem_roots nz).mpr
  simpa [Polynomial.IsRoot,P,linearValue,Polynomial.eval_finsetSum] using (mem_filter.mp ht).2

def cubicExponents : Fin 9 → ℕ := ![0,1,2,3,4,5,6,7,9]

theorem cubic_tensor (A B : Finset ℝ) (E : Finset (ℝ × ℝ)) (ends : E ⊆ A ×ˢ B)
    (large : 9*B.card + A.card*9 < E.card) (M : Fin 9 → Fin 9 → ℝ)
    (h : ∀ e ∈ E, linearValue (fun z j => z^(cubicExponents j))
      (fun j => linearValue (fun z i => z^(cubicExponents i)) (fun i => M i j) e.1) e.2 = 0) :
    M = 0 := by
  by_contra ne
  have inj : Function.Injective cubicExponents := by decide
  have degree : ∀ i, cubicExponents i ≤ 9 := by decide
  exact large.not_ge (tensor_budget A B E ends _ _ 9 9
    (sparse_poly_budget 9 cubicExponents inj degree A)
    (sparse_poly_budget 9 cubicExponents inj degree B) M ne h)
end TwoHit
#print axioms TwoHit.cubic_tensor
