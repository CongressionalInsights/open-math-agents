import RatioNeighbors

/-!
# Extending a list of reference rows without a popular proportionality
-/

namespace OrchardRoots.Fixed
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {A : Finset P} {E U : Finset (P × P)} {k n C R H : ℕ}
  {x z a : P} {s : P → P → ℝ} {u v g h : P → P}
variable {B : Finset P} {m K : ℕ}

def skip (A : Finset P) (E : Finset (P × P)) (s : P → P → ℝ) (n R : ℕ)
    (B : Finset P) :=
  B ∪ B.biUnion (fun a => A.filter fun x => follows A E s n R x a)

lemma few_skipped (p : Uncrowded A E s n R H) (many : B.card = m)
    (big : H ≤ n) (sz : 4*K*(m+1) ≤ H) (hp : 0 < H) :
    2*K*(skip A E s n R B).card ≤ n := by
  let F := fun a => A.filter fun x => follows A E s n R x a
  have pu : H*(B.biUnion F).card ≤ B.card*n := by
    refine (Nat.mul_le_mul_left H card_biUnion_le).trans ?_
    rw [mul_sum]
    exact (sum_le_sum (fun a (_ : a ∈ B) => (p a).le)).trans_eq (by rw [sum_const,smul_eq_mul])
  have total : H*(skip A E s n R B).card ≤ 2*(m+1)*n := by
    refine (Nat.mul_le_mul_left H (card_union_le B (B.biUnion F))).trans ?_
    rw [mul_add]
    apply (Nat.add_le_add (Nat.mul_le_mul_right _ big) pu).trans
    rw [many]
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [mul_left_comm H (2*K)]
  refine (Nat.mul_le_mul_left _ total).trans ?_
  calc
    _ = 4*K*(m+1)*n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ sz

lemma row_cut (d : Chords A E s) (an : A.card ≤ n)
    (mass : n^2 ≤ K*E.card) (ban : 2*K*B.card ≤ n) :
    n^2 ≤ 2*K*(E.filter fun l => l.1 ∉ B).card := by
  let D := E.filter fun l => l.1 ∉ B
  have f : E ⊆ D ∪ (B ×ˢ A) := by
    intro l hl
    by_cases e : l.1 ∈ B
    · exact mem_union_right _ (mem_product.mpr ⟨e,d.right _ hl⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hl,e⟩)
  have u := (card_le_card f).trans (card_union_le ..)
  rw [card_product] at u
  have q := Nat.mul_le_mul_left (2*K) u
  have t : 2*K*(B.card*A.card) ≤ n^2 := by
    rw [←mul_assoc,sq]
    exact Nat.mul_le_mul ban an
  rw [mul_add,mul_assoc 2 K E.card] at q
  change n^2 ≤ 2*K*D.card
  omega

lemma choose_row (p : Uncrowded A E s n R H) (d : Chords A E s) (an : A.card ≤ n)
    (us : U ⊆ E) (mass : n^2 ≤ K*U.card) (many : B.card = m)
    (big : H ≤ n) (sz : 4*K*(m+1) ≤ H) (hp : 0 < H) :
    ∃ x ∈ A, x ∉ skip A E s n R B ∧ ∃ V ⊆ U, n^2 ≤ (2*K)^2*V.card ∧
      ∀ e ∈ V, (x,e.2) ∈ E := by
  let G := skip A E s n R B
  let D := U.filter fun l => l.1 ∉ G
  have ds : D ⊆ U := filter_subset ..
  have de := ds.trans us
  have q := row_cut (d.sub us) an mass (few_skipped p many big sz hp)
  have xn : (D.image Prod.fst).card ≤ n :=
    (card_le_card (image_subset_iff.mpr (fun e h => d.left _ (de h)))).trans an
  have zn : (D.image Prod.snd).card ≤ n :=
    (card_le_card (image_subset_iff.mpr (fun e h => d.right _ (de h)))).trans an
  have np := hp.trans_le big
  have proj (f : P × P → P) (e : (D.image f).card ≤ n) :
      (@Finset.image _ _ (fun _ _ => Classical.propDecidable _) f D).card ≤ n := by
    rw [Subsingleton.elim (fun a b : P => Classical.propDecidable (a = b)) (inferInstance : DecidableEq P)]
    exact e
  obtain ⟨x,a,V,vs,h,t⟩ := many_neighbors Prod.snd Prod.fst (dense_nonempty np q)
    (proj _ zn) (proj _ xn) (fun u _ v _ f g => Prod.ext g f)
  rw [Subsingleton.elim (fun p q : P => Classical.propDecidable (p = q))
    (inferInstance : DecidableEq P)] at a
  obtain ⟨l,hl,rfl⟩ := mem_image.mp a
  refine ⟨l.1,d.left _ (de hl),(mem_filter.mp hl).2,V,vs.trans ds,kept_size np q h,?_⟩
  intro e he
  obtain ⟨f,w,u,v⟩ := t e he
  rw [←u,←v]
  exact de w

end
end OrchardRoots.Fixed

#print axioms OrchardRoots.Fixed.choose_row
