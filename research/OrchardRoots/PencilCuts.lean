import CrossingKeys

/-!
# The cost of making few cuts through a collection of source groups
-/

namespace OrchardRoots.Cuts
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

open Window (Uniform near Listed few_listed Reads)
variable {M H : ℕ} {E : ℝ² → Finset ℝ²}

variable {ι : Type*} {f : Line → ι} {i : ι}

lemma tag_count (p : Trio S T y x z) (a : A ⊆ T) (f : Line → ι) (h : ℝ) :
    (A.image (tag y x h f)).card ≤ S.card*((A.image f).card*2) := by
  have sub : A.image (tag y x h f) ⊆ S ×ˢ ((A.image f) ×ˢ (univ : Finset Bool)) := by
    intro r he
    obtain ⟨j,e,rfl⟩ := mem_image.mp he
    exact mem_product.mpr ⟨(p.pivot _ (a e)).1,mem_product.mpr
      ⟨mem_image_of_mem _ e,mem_univ _⟩⟩
  exact (card_le_card sub).trans_eq (by simp)

lemma tag_depth (p : Trio S T y x z) (o : Ordered S T h v)
    (a : A ⊆ T) (dep : (cuts A v h y x f l).card ≤ H) :
    (meeting A v Prod.fst (tag y x h f) y l).card ≤ 2*H := by
  let F := cuts A v h y x f l
  have sub : meeting A v Prod.fst (tag y x h f) y l ⊆
      {y l} ×ˢ (F ×ˢ (univ : Finset Bool)) := by
    rintro ⟨q,i,b⟩ e
    obtain ⟨_,eq,g⟩ := mem_filter.mp e
    change q = y l at eq
    subst q
    exact mem_product.mpr ⟨mem_singleton_self _,mem_product.mpr
      ⟨through_cut p o a g,mem_univ _⟩⟩
  refine (card_le_card sub).trans ?_
  simpa only [card_product,card_singleton,one_mul,card_univ,Fintype.card_bool,
    mul_comm] using Nat.mul_le_mul_left 2 dep

lemma cut_count (u : Uniform D C b s) (bs : b ≤ s)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (p : Trio S T y x z)
    (o : Ordered S T h v) (lo : s ≤ m) (hi : m ≤ S.card) (a : A ⊆ T)
    (bound : ∀ q ∈ S, (E q).card ≤ M)
    (fits : ∀ l ∈ A, ∀ j ∈ A, y j = y l → f j = f l → x j ∈ E (x l))
    (dep : ∀ l ∈ A, (cuts A v h y x f l).card ≤ H) :
    C*A.card ≤ 2*H*(S.card^2 + C*(((2*M)^r * (Freeze.degree D)^2) * S.card)) +
      C*(S.card*((A.image f).card*2)*(2*m)) := by
  have same (l) (el : l ∈ A) (j) (ej : j ∈ A)
      (eq : tag y x h f j = tag y x h f l) : x j ∈ E (x l) :=
    fits _ el _ ej (congrArg Prod.fst eq) (congrArg (fun a => a.2.1) eq)
  refine (interval_bound u bs cap p o lo hi a bound (P := Prod.fst)
    (fun _ _ => rfl) same (fun l e => tag_depth p o a (dep l e))).trans ?_
  refine Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_))
  convert! tag_count p a f h using 1
  congr 2
  exact Subsingleton.elim ..

end
end OrchardRoots.Cuts

#print axioms OrchardRoots.Cuts.tag_depth
#print axioms OrchardRoots.Cuts.cut_count
