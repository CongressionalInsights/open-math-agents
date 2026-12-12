import PenCost

/-!
# A two-stage crossing inequality retaining the term for missing edges
-/

namespace OrchardRoots.Shore
open Finset
open scoped Classical
noncomputable section

variable {α β ι : Type} {V U : Finset α} {P : Finset β} {E F : Finset ι}
    {A D : Finset (ι × ι)} {b r k m d n : ℕ} {e j : ι}
variable {Z : Sheet α β ι} {L : Finset β}

lemma Valid.cut_sites (ok : Valid Z) (c : ι × ι) (i : c ∈ Z.cuts) :
    Z.vertices c ⊆ Z.sites := by
  obtain ⟨u,v⟩ := ok.member _ (mem_union_right _ i)
  exact union_subset (ok.site _ u) (ok.site _ v)

/-- The two sampling rates may be different. This keeps the dependence
on the number of allowed conflicts linear in the last term of the eventual bound. -/
theorem Valid.sample (ok : Valid Z) (bp : 0 < b) (rp : 0 < r) :
    b*r^2*Z.edges.card ≤ 48*b^2*r^3*Z.sites.card + r^2*Z.clashes.card + Z.cuts.card := by
  let z : Fin r := ⟨0,rp⟩
  have e := pay_subset Z.sites z Z.edges Z.ends ok.two ok.site
  have q (p) (i : p ∈ Z.clashes) := (ok.member _ (mem_union_left _ i)).1
  have a := pay_subset Z.sites z Z.clashes (fun p => Z.ends p.1)
    (fun _ i => ok.two _ (q _ i)) (fun _ i => ok.site _ (q _ i))
  have c := pay_subset Z.sites z Z.cuts Z.vertices ok.four ok.cut_sites
  have v := paid_vertices Z.sites z
  let E := ∑ f : Z.sites → Fin r, (Z.onSites (retain Z.sites z f)).card
  let A := ∑ f : Z.sites → Fin r, (Z.near (retain Z.sites z f)).card
  let D := ∑ f : Z.sites → Fin r, (Z.far (retain Z.sites z f)).card
  let m := ∑ f : Z.sites → Fin r, (retain Z.sites z f).card
  change r^2*E = _ at e
  change r^2*A = _ at a
  change r^4*D = _ at c
  change r*m = _ at v
  have h : b*E ≤ b^2*(48*m) + (A+D) := by
    unfold E A D m
    simp only [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun f _ => ok.sample_pens (U := retain Z.sites z f) (filter_subset ..) bp
  apply Nat.le_of_mul_le_mul_left _ (pow_pos rp Z.sites.card)
  calc
    _ = b*r^2*(r^Z.sites.card*Z.edges.card) := by ring
    _ = r^4*(b*E) := by rw [← e];ring
    _ ≤ _ := Nat.mul_le_mul_left _ h
    _ = 48*b^2*r^3*(r*m) + r^2*(r^2*A) + r^4*D := by ring
    _ = _ := by rw [v,a,c];ring

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.Valid.sample
