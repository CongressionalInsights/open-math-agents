import BatchedPairs

/-!
# Both sides of a vertex whose sign pattern is close to one reference
-/

namespace OrchardRoots.Belt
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


def inversion (f : Wires α) : Wires α where
  speed := fun p => - f.speed p
  offset := fun p => - f.offset p

lemma opposite (f : Wires α) (p : α) (t : ℝ) :
    (inversion f).value p t = -f.value p t := by simp [value,inversion,add_comm]

lemma inversion_inj (i : Set.InjOn f.speed ↑A) : Set.InjOn (inversion f).speed ↑A :=
  fun _ a _ b e => i a b (neg_inj.mp e)

def lower (f : Wires α) (B : Finset α) (s w : ℝ) := B.filter fun p => f.value p s ≤ w
def upper (f : Wires α) (B : Finset α) (s w : ℝ) := B.filter fun p => w ≤ f.value p s

structure Corner (f : Wires α) (A B : Finset α) (k : ℕ) (p q : α) (s : ℝ) : Prop where
  left : p ∈ A
  right : q ∈ A
  diff : p ≠ q
  equal : f.value p s = f.value q s
  low : (lower f B s (f.value p s)).card ≤ k
  high : (upper f (A \ B) s (f.value p s)).card ≤ k

lemma Corner.flip (e : Corner f A B k p q s) : Corner f A B k q p s :=
  ⟨e.right,e.left,e.diff.symm,e.equal.symm,
    by rw [←e.equal]; exact e.low,by rw [←e.equal]; exact e.high⟩

lemma Corner.pos (e : Corner f A B k p q s) (a : p ∈ B) (b : q ∈ B) :
    f.Hit B k p q := ⟨s,a,b,e.diff,e.equal,e.low⟩

lemma Corner.nonpos (e : Corner f A B k p q s) (a : p ∉ B) (b : q ∉ B) :
    (inversion f).Hit (A \ B) k p q := by
  refine ⟨s,mem_sdiff.mpr ⟨e.left,a⟩,mem_sdiff.mpr ⟨e.right,b⟩,e.diff,
    by rw [opposite,opposite,e.equal],?_⟩
  refine (card_le_card ?_).trans e.high
  intro r er
  obtain ⟨i,j⟩ := mem_filter.mp er
  rw [opposite,opposite] at j
  exact mem_filter.mpr ⟨i,neg_le_neg_iff.mp j⟩

lemma corner_of_near (c : Cap f A 4) (i : p ∈ A) (j : q ∈ A) (n : p ≠ q)
    (l : f.value p s = f.value q s) 
    (h : dist (region f A s (f.value p s)) B ≤ k) :
    Corner f A B (k+4) p q s := by
  let X := region f A s (f.value p s)
  refine ⟨i,j,n,l,?_,?_⟩
  · refine (card_le_card ?_).trans (h.trans (Nat.le_add_right ..))
    intro r e
    obtain ⟨b,w⟩ := mem_filter.mp e
    exact mem_symmDiff.mpr (Or.inr ⟨b,fun e => w.not_gt (mem_filter.mp e).2⟩)
  have d : upper f (A \ B) s (f.value p s) ⊆ (X ∆ B) ∪
      A.filter fun r => f.value r s = f.value p s := by
    intro r e
    obtain ⟨m,w⟩ := mem_filter.mp e
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    rcases w.eq_or_lt with u|u
    · exact mem_union_right _ (mem_filter.mpr ⟨a,u.symm⟩)
    exact mem_union_left _ (mem_symmDiff.mpr (Or.inl ⟨mem_filter.mpr ⟨a,u⟩,b⟩))
  exact (card_le_card d).trans ((card_union_le ..).trans (Nat.add_le_add h (c _ _)))

end
end OrchardRoots.Belt

#print axioms OrchardRoots.Belt.corner_of_near
