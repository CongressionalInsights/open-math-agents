import TerminalRules

/-!
# Sampling support lines separately from the vertices
-/

namespace OrchardRoots.Shore
open Finset
open scoped Classical
noncomputable section

variable {α β ι : Type} {V U : Finset α} {P : Finset β} {E F : Finset ι}
    {A D : Finset (ι × ι)} {b r k m d n : ℕ} {e j : ι}
variable {Z : Sheet α β ι} {L : Finset β}

def Sheet.single (Z : Sheet α β ι) (e : ι) := ({Z.pen e} : Finset β)

lemma Valid.drawing (ok : Valid Z) (u : U ⊆ Z.sites) (L : Finset β) :
    (keepOn (Z.onSites U) Z.single L).card ≤
      48*U.card + ((keepOn (Z.near U) Z.pins L).card + (keepOn (Z.far U) Z.pins L).card) := by
  let E := keepOn (Z.onSites U) Z.single L
  let A := keepOn (Z.near U) Z.pins L
  let D := keepOn (Z.far U) Z.pins L
  let B := (A ∪ D).image Prod.fst
  have it (e) (i : e ∈ E) : e ∈ Z.edges ∧ Z.ends e ⊆ U ∧ Z.pen e ∈ L := by
    obtain ⟨j,k⟩ := mem_filter.mp i
    exact ⟨(mem_filter.mp j).1,(mem_filter.mp j).2,k (mem_singleton_self _)⟩
  have cost : (E \ B).card ≤ 48*U.card := by
    apply ok.no_clash u (fun _ i => (it _ (mem_sdiff.mp i).1).1)
      (fun _ i => (it _ (mem_sdiff.mp i).1).2.1)
    intro e i j t
    obtain ⟨a,z⟩ := mem_sdiff.mp i
    obtain ⟨_,p,q⟩ := it e a
    obtain ⟨_,r,s⟩ := it j (mem_sdiff.mp t).1
    have together : Z.pins (e,j) ⊆ L := insert_subset q (singleton_subset_iff.mpr s)
    exact ⟨fun x => z (mem_image.mpr ⟨(e,j),
      mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨x,p⟩,together⟩),rfl⟩),
      fun x => z (mem_image.mpr ⟨(e,j),
      mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨x,union_subset p r⟩,together⟩),rfl⟩)⟩
  have low : B.card ≤ A.card+D.card := card_image_le.trans (card_union_le ..)
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add cost low)

lemma Valid.pins (ok : Valid Z) {p : ι × ι} (j : p ∈ Z.clashes ∪ Z.cuts) :
    (Z.pins p).card = 2 ∧ Z.pins p ⊆ Z.pens :=
  ⟨card_pair (ok.diff p j),insert_subset (ok.drawn _ (ok.member p j).1)
    (singleton_subset_iff.mpr (ok.drawn _ (ok.member p j).2))⟩

theorem Valid.sample_pens (ok : Valid Z) (u : U ⊆ Z.sites) (bp : 0 < b) :
    b*(Z.onSites U).card ≤ b^2*(48*U.card) + ((Z.near U).card + (Z.far U).card) := by
  let z : Fin b := ⟨0,bp⟩
  have e := pay_subset (k := 1) Z.pens z (Z.onSites U) Z.single
    (fun _ _ => card_singleton _) (fun _ i => singleton_subset_iff.mpr
      (ok.drawn _ (mem_filter.mp i).1))
  have a (p) (i : p ∈ Z.near U) := ok.pins (p := p)
    (mem_union_left _ (mem_filter.mp i).1)
  have d (p) (i : p ∈ Z.far U) := ok.pins (p := p)
    (mem_union_right _ (mem_filter.mp i).1)
  have l := pay_subset Z.pens z (Z.near U) Z.pins (fun _ i => (a _ i).1) (fun _ i => (a _ i).2)
  have k := pay_subset Z.pens z (Z.far U) Z.pins (fun _ i => (d _ i).1) (fun _ i => (d _ i).2)
  have h := Nat.mul_le_mul_left (b^2) (sum_le_sum (s := univ) (fun f _ =>
    ok.drawing u (retain Z.pens z f)))
  rw [sum_add_distrib,sum_add_distrib,paid_const,mul_add (b^2),mul_add (b^2) _ _,
    l,k,pow_two, mul_assoc] at h
  rw [pow_one] at e
  rw [e] at h
  apply Nat.le_of_mul_le_mul_left _ (pow_pos bp Z.pens.card)
  convert! h using 1 <;> ring

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.Valid.drawing
#print axioms OrchardRoots.Shore.Valid.sample_pens
