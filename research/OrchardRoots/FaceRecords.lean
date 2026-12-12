import SquareDensity

/-!
# Each opposite pair remembers the original two records
-/

namespace OrchardRoots.Frame
open Finset
open scoped Classical
noncomputable section

variable {α ι : Type} {T U : Finset ι} {m C K : ℕ} {j i : Fin 4}
    {r s l k : ι} {f : ι → Fin 4 → α} {a b c d : Fin 4 × α}

def read (f : ι → Fin 4 → α) (u : ι × ι) (i : Fin 4) :=
  if i.val < 2 then f u.1 i else f u.2 i

def On (f : ι → Fin 4 → α) (u : ι × ι) (i j : Fin 4) (r : ι) :=
  f r i = read f u i ∧ f r j = read f u j

variable {u v : ι × ι}

lemma left_on (f : ι → Fin 4 → α) (u : ι × ι) : On f u 0 1 u.1 := by
  simp [On,read]

lemma right_on (f : ι → Fin 4 → α) (u : ι × ι) : On f u 2 3 u.2 := by
  simp [On,read]

lemma every_edge (s : u ∈ squares T f) (i j : Fin 4) :
    ∃ r ∈ T, On f u i j r := by
  obtain ⟨e,k⟩ := mem_filter.mp s
  obtain ⟨l,p⟩ := mem_product.mp e
  rcases lt_or_ge i.val 2 with a|a <;> rcases lt_or_ge j.val 2 with b|b
  · exact ⟨u.1,l,by simp [On,read,a,b]⟩
  · obtain ⟨r,x,y,z⟩ := k i j a b
    exact ⟨r,x,by simp [On,read,a,not_lt.mpr b,y,z]⟩
  · obtain ⟨r,x,y,z⟩ := k j i b a
    exact ⟨r,x,by simp [On,read,b,not_lt.mpr a,y,z]⟩
  exact ⟨u.2,p,by simp [On,read,not_lt.mpr a,not_lt.mpr b]⟩

lemma remembers (g : Unique T f) (a : u ∈ T ×ˢ T) (b : v ∈ T ×ˢ T)
    (e : ∀ i, read f u i = read f v i) : u = v := by
  obtain ⟨i,j⟩ := mem_product.mp a
  obtain ⟨k,l⟩ := mem_product.mp b
  exact Prod.ext (g _ i _ k 0 1 (by decide) (e 0) (e 1))
    (g _ j _ l 2 3 (by decide) (e 2) (e 3))

abbrev Order4 := Fin 4 → Fin 4

def Records (f : ι → Fin 4 → α) (p : Order4) (u e : ι × ι) :=
  On f u (p 0) (p 1) e.1 ∧ On f u (p 2) (p 3) e.2

lemma opposite_unique {p : Order4} {e : ι × ι} (g : Unique T f) (a : u ∈ T ×ˢ T)
    (b : v ∈ T ×ˢ T) (perm : Function.Surjective p)
    (l : Records f p u e) (r : Records f p v e) : u = v := by
  apply remembers g a b
  intro i
  obtain ⟨j,rfl⟩ := perm i
  fin_cases j
  · exact l.1.1.symm.trans r.1.1
  · exact l.1.2.symm.trans r.1.2
  · exact l.2.1.symm.trans r.2.1
  exact l.2.2.symm.trans r.2.2

def Adjacent (f : ι → Fin 4 → α) (p : Order4) (u e : ι × ι) :=
  On f u (p 0) (p 1) e.1 ∧ On f u (p 0) (p 2) e.2

lemma adjacent_unique {p : Order4} {e : ι × ι} (g : Unique T f) (a : u ∈ T ×ˢ T)
    (b : v ∈ T ×ˢ T) (perm : Function.Surjective p)
    (l : Adjacent f p u e) (r : Adjacent f p v e)
    (w : read f u (p 3) = read f v (p 3)) : u = v := by
  apply remembers g a b
  intro i
  obtain ⟨j,rfl⟩ := perm i
  fin_cases j
  · exact l.1.1.symm.trans r.1.1
  · exact l.1.2.symm.trans r.1.2
  · exact l.2.2.symm.trans r.2.2
  exact w

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.every_edge
#print axioms OrchardRoots.Frame.remembers
#print axioms OrchardRoots.Frame.opposite_unique
#print axioms OrchardRoots.Frame.adjacent_unique
