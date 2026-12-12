import Mathlib

/-!
# Short paths through a finite set of regions
-/

namespace OrchardRoots.Reach
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {F A B H L U V : Finset α} {x y z : α} {k m n d : ℕ}


/-- H is the set of all visited regions, including the two ends. -/
structure Roads (α : Type) where
  path : α → α → Finset α → Prop
  start : ∀ {x y H}, path x y H → x ∈ H
  finish : ∀ {x y H}, path x y H → y ∈ H
  rev : ∀ {x y H}, path x y H → path y x H
  cut : ∀ {x y H z}, path x y H → z ∈ H → z ≠ y →
    ∃ B ⊆ H, y ∉ B ∧ path x z B

structure Arc (α : Type) where
  src : α
  dst : α
  seen : Finset α

def Arc.pair (p : Arc α) : Finset α := {p.src,p.dst}

variable {G : Roads α} {p q : Arc α} {P Q : Finset (Arc α)}

structure Link (G : Roads α) (F A : Finset α) (k : ℕ) (p : Arc α) : Prop where
  route : G.path p.src p.dst p.seen
  all : p.seen ⊆ F
  short : p.seen.card ≤ k
  first : p.src ∈ A
  last : p.dst ∈ A
  diff : p.src ≠ p.dst
  only : ∀ z ∈ p.seen, z ∈ A → z ∈ p.pair

structure Clean (G : Roads α) (F A : Finset α) (k : ℕ) (P : Finset (Arc α)) : Prop where
  valid : ∀ p ∈ P, Link G F A k p
  simple : Set.InjOn (fun p : Arc α => p.pair) (↑P : Set (Arc α))
  share : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ z ∈ p.seen, z ∈ q.seen → z ∈ A

def Sparse (G : Roads α) (F : Finset α) : Prop :=
  ∀ {A : Finset α} {k : ℕ} {P : Finset (Arc α)}, A ⊆ F → Clean G F A k P → P.card ≤ 3*A.card

def arcPool (F : Finset α) : Finset (Arc α) :=
  (F ×ˢ F ×ˢ F.powerset).image fun t => ⟨t.1,t.2.1,t.2.2⟩

lemma Link.inside (l : Link G F A k p) : p ∈ arcPool F :=
  mem_image.mpr ⟨(p.src,p.dst,p.seen),mem_product.mpr ⟨l.all (G.start l.route),
    mem_product.mpr ⟨l.all (G.finish l.route),mem_powerset.mpr l.all⟩⟩,rfl⟩

lemma Clean.extend (v : Clean G F A k P) (l : Link G F A k p)
    (new : ∀ q ∈ P, p.pair ≠ q.pair)
    (free : ∀ q ∈ P, ∀ z ∈ p.seen, z ∈ q.seen → z ∈ A) : Clean G F A k (insert p P) := by
  refine ⟨fun q e => (mem_insert.mp e).elim (fun c => c.symm ▸ l) (v.valid q),?_,?_⟩
  · intro a i b j t
    rcases mem_insert.mp i with rfl|hi <;> rcases mem_insert.mp j with rfl|hj
    · rfl
    · exact (new b hj t).elim
    · exact (new a hi t.symm).elim
    exact v.simple hi hj t
  intro a i b j ne z x y
  rcases mem_insert.mp i with rfl|hi <;> rcases mem_insert.mp j with rfl|hj
  · exact (ne rfl).elim
  · exact free _ hj z x y
  · exact free _ hi z y x
  exact v.share a hi b hj ne z x y

theorem pack (G : Roads α) (F A : Finset α) (k : ℕ) :
    ∃ P : Finset (Arc α), Clean G F A k P ∧ ∀ p, Link G F A k p →
      (∃ q ∈ P, p.pair = q.pair) ∨ ∃ q ∈ P, ∃ z ∈ p.seen, z ∈ q.seen ∧ z ∉ A := by
  let V := (arcPool F).powerset.filter (Clean G F A k)
  have e : (∅ : Finset (Arc α)) ∈ V := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    ⟨by simp,by simp,by simp⟩⟩
  obtain ⟨P,ok,max⟩ := exists_max_image V card ⟨_,e⟩
  obtain ⟨w,c⟩ := mem_filter.mp ok
  refine ⟨P,c,?_⟩
  intro p l
  by_contra! nope
  have a := c.extend l nope.1 (fun q i z j h => nope.2 q i z j h)
  have inside := mem_powerset.mpr (insert_subset l.inside (mem_powerset.mp w))
  have l' := max (insert p P) (mem_filter.mpr ⟨inside,a⟩)
  rw [card_insert_of_notMem (fun i => nope.1 p i rfl)] at l'
  omega

end
end OrchardRoots.Reach

#print axioms OrchardRoots.Reach.pack
