import SegmentBound

/-!
# Putting each shared contact into the right terminal region
-/

namespace OrchardRoots.Reach
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {F A B H L U V : Finset α} {x y z : α} {k m n d : ℕ}
variable {G : Roads α} {p q : Arc α} {P Q : Finset (Arc α)} {D : α → Finset α}

open scoped EuclideanGeometry
open Metric
variable {c : ℝ² → α} {a b w : ℝ²} {J : Set ℝ²}

open scoped Pointwise Topology
open Filter
variable {δ : ℝ} {K L₀ L₁ : Set ℝ²}

variable {h : ConvexColors c} {X Y : P → ℝ²}


lemma same_pair (u : x ∈ p.pair) (v : y ∈ p.pair) (d : x ≠ y) :
    p.pair = ({x,y} : Finset α) := by
  refine (eq_of_subset_of_card_le (show ({x,y} : Finset α) ⊆ p.pair from
    insert_subset u (singleton_subset_iff.mpr v)) ?_).symm
  rw [card_pair d]
  exact pair_card p

lemma Clean.common (ok : Clean G F A k P) {p q : P} (n : p ≠ q)
    (i : x ∈ p.val.seen) (j : x ∈ q.val.seen)
    (u : y ∈ p.val.pair) (v : y ∈ q.val.pair) : x = y := by
  have a := ok.share _ p.property _ q.property (fun e => n (Subtype.ext e)) x i j
  have m := (ok.valid _ p.property).only _ i a
  have l := (ok.valid _ q.property).only _ j a
  exact Classical.byContradiction fun d =>
    n (Subtype.ext (ok.simple p.property q.property ((same_pair m u d).trans (same_pair l v d).symm)))

theorem terminal (ok : Clean (roads h) F A k P) (root : ∃ a, c a = x)
    (left : ∀ p : P, c (X p) = p.val.src) (right : ∀ p : P, c (Y p) = p.val.dst)
    (hit : ∀ p : P, ∀ w ∈ segment ℝ (X p) (Y p), c w ∈ p.val.seen) :
    ∃ B : Set ℝ², B.Nonempty ∧ IsCompact B ∧ IsPreconnected B ∧ (∀ w ∈ B, c w = x) ∧
      (∀ p : P, x = p.val.src → X p ∈ B) ∧ (∀ p : P, x = p.val.dst → Y p ∈ B) ∧
      ∀ p q : P, p ≠ q → x ∈ p.val.pair → x ∈ q.val.pair →
        ∀ w ∈ segment ℝ (X p) (Y p), w ∈ segment ℝ (X q) (Y q) → w ∈ B := by
  obtain ⟨r,er⟩ := root
  let L := {p : P // x = p.val.src}
  let R := {p : P // x = p.val.dst}
  let W := {u : P × P // u.1 ≠ u.2 ∧ x ∈ u.1.val.pair ∧ x ∈ u.2.val.pair}
  let tip := (insert r (Set.range (fun p : L => X p.val) ∪ Set.range (fun p : R => Y p.val)))
  let J := fun p : P => segment ℝ (X p) (Y p)
  let S := ⋃ e : W, J e.val.1 ∩ J e.val.2
  have co : IsCompact (tip ∪ S) :=
    ((Set.finite_range _).union (Set.finite_range _)).insert r |>.isCompact |>.union
      (isCompact_iUnion fun _ => (compact_segment ..).inter (compact_segment ..))
  have sub (w) (ew : w ∈ tip ∪ S) : c w = x := by
    rcases ew with (ew | ew) | ew
    · exact (show w = r from ew) ▸ er
    · rcases ew with ⟨p,rfl⟩|⟨p,rfl⟩
      · exact (left _).trans p.property.symm
      exact (right _).trans p.property.symm
    obtain ⟨e,i,j⟩ := Set.mem_iUnion.mp ew
    exact ok.common e.property.1 (hit _ _ i) (hit _ _ j) e.property.2.1 e.property.2.2
  have ro : r ∈ tip ∪ S := Or.inl (Set.mem_insert ..)
  obtain ⟨B,t,a,b,u⟩ := connected_patch h ⟨_,ro⟩ co sub
  refine ⟨B,⟨r,t ro⟩,a,b,u,?_,?_,?_⟩
  · exact fun p e => t (Or.inl (Or.inr (Or.inl ⟨⟨p,e⟩,rfl⟩)))
  · exact fun p e => t (Or.inl (Or.inr (Or.inr ⟨⟨p,e⟩,rfl⟩)))
  intro p q n i j w l m
  exact t (Or.inr (Set.mem_iUnion.mpr ⟨⟨(p,q),n,i,j⟩,l,m⟩))

end
end OrchardRoots.Reach

#print axioms OrchardRoots.Reach.terminal
