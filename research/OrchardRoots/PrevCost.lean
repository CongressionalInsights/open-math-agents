import ClockBins

/-!
# The preceding block pays for each noninitial block that is occupied
-/

namespace OrchardRoots.Band
open Finset
open scoped Classical
noncomputable section

open scoped EuclideanGeometry symmDiff
open Zone (Wires)
variable {α : Type} {A B F P Q R S T U V X Y Z : Finset α}
  {a b p q z : α} {k m n d D : ℕ} {𝓕 : Finset (Finset α)}
  {f : Wires α} {s t w r ρ : ℝ} {x y u : ℝ²}

open Zone (Cap Nested Covers)
open Zone.Wires
variable {I : Finset ℝ} {J L : Finset (α × α)}

open Belt (region dist flip triangle)
variable {i j l c h v : ℕ} {σ τ : ℝ}


def interval (I : Finset ℝ) (m j : ℕ) := I.filter fun s => bin I m s = j

lemma interval_size (I : Finset ℝ) (p : 0 < m) (j : ℕ) : (interval I m j).card ≤ m := by
  have sub : interval I m j ⊆ I := filter_subset ..
  rw [←card_image_of_injOn ((epoch_inj I).mono (coe_subset.mpr sub))]
  refine (card_le_card (show (interval I m j).image (epoch I) ⊆ Ico (j*m) (j*m+m) from ?_)).trans ?_
  · exact image_subset_iff.mpr fun _ e => mem_Ico.mpr (in_bin p (mem_filter.mp e).2)
  rw [Nat.card_Ico,Nat.add_sub_cancel_left]

lemma full_interval (p : 0 < m) (a : j*m+m ≤ I.card) : m ≤ (interval I m j).card := by
  have sub : Ico (j*m) (j*m+m) ⊆ (interval I m j).image (epoch I) := by
    intro i e
    obtain ⟨u,v⟩ := mem_Ico.mp e
    have x := mem_range.mpr (v.trans_le a)
    rw [←epochs] at x
    obtain ⟨s,h,rfl⟩ := mem_image.mp x
    have l : bin I m s = j := by
      apply le_antisymm
      · apply Nat.le_of_lt_succ
        rw [bin,Nat.div_lt_iff_lt_mul p,Nat.succ_mul]
        exact v
      exact (Nat.le_div_iff_mul_le p).mpr u
    exact mem_image.mpr ⟨s,mem_filter.mpr ⟨h,l⟩,rfl⟩
  simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using (card_le_card sub).trans card_image_le

lemma bin_count {H : Finset ℕ} {J : Finset ℝ} (p : 0 < m)
    (ok : ∀ j ∈ H, ∃ s, bin I m s = j ∧
      ∀ t ∈ I, epoch I t ≤ epoch I s → epoch I s ≤ epoch I t + 2*m → t ∈ J) :
    H.card*m ≤ J.card+m := by
  let W := fun j => interval I m (j-1)
  have one (j) (e : j ∈ H.erase 0) : m ≤ (W j).card ∧ W j ⊆ J := by
    obtain ⟨n,g⟩ := mem_erase.mp e
    obtain ⟨s,b,d⟩ := ok j g
    obtain ⟨lo,hi⟩ := in_bin p b
    have eq : (j-1)*m+m = j*m := by rw [←add_one_mul,Nat.sub_add_cancel (by omega : 1 ≤ j)]
    refine ⟨full_interval p (eq.le.trans (lo.trans (card_filter_le ..))),?_⟩
    intro t et
    obtain ⟨i,a⟩ := mem_filter.mp et
    obtain ⟨u,v⟩ := in_bin p a
    exact d t i (by omega) (by omega)
  have dis : Set.PairwiseDisjoint (↑(H.erase 0)) W := by
    intro j a k b n
    apply disjoint_left.mpr
    intro t i l
    have e := (mem_filter.mp i).2.symm.trans (mem_filter.mp l).2
    have f := (mem_erase.mp a).1
    have g := (mem_erase.mp b).1
    omega
  have s : (H.erase 0).biUnion W ⊆ J := biUnion_subset.mpr fun _ e => (one _ e).2
  have c := card_le_card s
  rw [card_biUnion dis] at c
  have cost := (sum_le_sum (fun _ e => (one _ e).1)).trans c
  rw [sum_const,smul_eq_mul] at cost
  have less : H.card ≤ (H.erase 0).card + 1 := by
    refine le_trans (card_le_card (show H ⊆ insert 0 (H.erase 0) from ?_)) (card_insert_le ..)
    intro x h
    by_cases z : x = 0
    · exact mem_insert.mpr (Or.inl z)
    exact mem_insert_of_mem (mem_erase.mpr ⟨z,h⟩)
  refine (Nat.mul_le_mul_right m less).trans ?_
  rw [add_one_mul]
  omega

end
end OrchardRoots.Band

#print axioms OrchardRoots.Band.interval_size
#print axioms OrchardRoots.Band.full_interval
#print axioms OrchardRoots.Band.bin_count
