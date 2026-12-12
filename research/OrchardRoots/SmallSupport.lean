import LinkSections

/-!
# Counting the actual ordered pairs of links supporting common witnesses
-/

namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial LatinTable
open scoped Classical
noncomputable section


variable {L : Latin} {n k d C D R : ℕ} {A : Finset P}

def supportCost (k d D : ℕ) := sectionCost d (D*d*k^2) * (d*k^2)^2

def markedRows (L : Latin) (A : Finset P) (F : Finset (Finset P)) :=
  L.rows ∩ F.biUnion fun B => tracePairs A B ×ˢ tracePairs A B

lemma marked_bound (cap : Capped A k) (an : A.card ≤ n)
    (big : blockSize d (D*d*k^2) ≤ n) (F : Finset (Finset P))
    (sec : ∀ B ∈ F, Section (A.image Prod.fst) d B)
    (rich : ∀ B ∈ F, n ≤ (D*d*k^2)*B.card) :
    (markedRows L A F).card ≤ supportCost k d D * n^3 := by
  have le : (A.image Prod.fst).card ≤ n := card_image_le.trans an
  have many := rich_sections F le big sec rich
  refine (card_le_card inter_subset_right).trans <| card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ F, (d*n*k^2)^2 := by
      apply sum_le_sum
      intro B hb
      have size : B.card ≤ d*n := (sec _ hb).cost.trans (Nat.mul_le_mul_left _ le)
      have p := (trace_le cap B).trans (Nat.mul_le_mul_right _ size)
      rw [card_product,sq]
      exact Nat.mul_le_mul p p
    _ = F.card * (d*n*k^2)^2 := by rw [sum_const,smul_eq_mul]
    _ ≤ sectionCost d (D*d*k^2)*n * (d*n*k^2)^2 := Nat.mul_le_mul_right _ many
    _ = supportCost k d D * n^3 := by unfold supportCost; ring

lemma selected_sq (rows : L.A ⊆ A) {F : Finset (Finset P)} {B : Finset P}
    (hb : B ∈ F) (w : P × P) :
    (selected L w B).card^2 ≤ ((markedRows L A F).filter fun q => L.square q w).card := by
  rw [sq,← card_product]
  apply card_le_card
  intro q h
  obtain ⟨g,j⟩ := mem_product.mp h
  obtain ⟨a,b⟩ := mem_filter.mp (mem_filter.mp g).1
  obtain ⟨c,e⟩ := mem_filter.mp (mem_filter.mp j).1
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_product.mpr ⟨a,c⟩,
    mem_biUnion.mpr ⟨B,hb,mem_product.mpr ⟨selected_inside rows g,selected_inside rows j⟩⟩⟩,b,e⟩

theorem small_support (cap : Capped A k) (an : A.card ≤ n)
    (rows : L.A ⊆ A) (linked : Linked L d) (D : ℕ)
    (big : blockSize d (D*d*k^2) ≤ n) :
    ∃ W ⊆ L.rows, W.card ≤ supportCost k d D * n^3 ∧
      (∑ w ∈ largePairs L n D, (sources L w).card^2) ≤
        d^2 * ∑ q ∈ W, (L.witnesses q).card := by
  have np : 0 < n := (Nat.succ_pos _).trans_le big
  choose! B hB rich hits using fun w (h : w ∈ largePairs L n D) => rich_picks rows linked cap np h
  let F := (largePairs L n D).image B
  let W := markedRows L A F
  have top : W.card ≤ supportCost k d D * n^3 :=
    marked_bound cap an big F (by
      intro a ha
      obtain ⟨w,h,rfl⟩ := mem_image.mp ha
      exact hB w h) (by
      intro a ha
      obtain ⟨w,h,rfl⟩ := mem_image.mp ha
      exact rich w h)
  refine ⟨W,inter_subset_left,top,?_⟩
  calc
    _ ≤ ∑ w ∈ largePairs L n D, d^2 * (W.filter fun q => L.square q w).card := by
      apply sum_le_sum
      intro w hw
      apply (Nat.pow_le_pow_left (hits w hw) 2).trans
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (selected_sq rows (mem_image_of_mem B hw) w)
    _ = d^2 * ∑ q ∈ W, ((largePairs L n D).filter (L.square q)).card := by
      rw [← mul_sum]
      exact congrArg (d^2 * ·) (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun w q => L.square q w))
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum fun _ _ =>
      card_le_card (filter_subset_filter _ (filter_subset ..)))

end
end OrchardRoots.Cross

#print axioms OrchardRoots.Cross.small_support
