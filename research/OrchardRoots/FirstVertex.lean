import ZoneCorners

/-!
# Encoding a nontrivial region at a vertex and resolving its ties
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


def ties (f : Wires α) (A : Finset α) (s w : ℝ) :=
  A.filter fun r => f.value r s = w

lemma at_vertex (u : Set.InjOn f.speed ↑A)
    (x : X = region f A t w) (ne : X ≠ ∅) (full : X ≠ A) :
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∃ s, f.value p s = f.value q s ∧
      X ∆ region f A s (f.value p s) ⊆ ties f A s (f.value p s) := by
  have sub : X ⊆ A := x ▸ filter_subset ..
  let G := (A \ X) ×ˢ X
  have live : G.Nonempty :=
    (sdiff_nonempty.mpr (fun a => full (Subset.antisymm sub a))).product
      (nonempty_iff_ne_empty.mpr ne)
  have facts (p q : α) (e : (p,q) ∈ G) :
      p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ f.value p t < f.value q t := by
    obtain ⟨b,a⟩ := mem_product.mp e
    obtain ⟨i,n⟩ := mem_sdiff.mp b
    refine ⟨i,sub a,fun eq => n (eq ▸ a),?_⟩
    rw [x] at a n
    exact lt_of_le_of_lt (le_of_not_gt fun g => n (mem_filter.mpr ⟨i,g⟩))
      (mem_filter.mp a).2
  obtain ⟨⟨p,q⟩,e,best⟩ := exists_min_image G (fun h => |f.meet h.1 h.2-t|) live
  obtain ⟨i,j,n,_⟩ := facts p q e
  obtain ⟨l,r⟩ := mem_product.mp e
  let s := f.meet p q
  have eq : f.value p s = f.value q s :=
    meet_value (show f.speed p ≠ f.speed q from fun g => n (u i j g))
  have hold (a b : α) (ka : a ∈ A \ X) (lb : b ∈ X) : f.value a s ≤ f.value b s := by
    have h : (a,b) ∈ G := mem_product.mpr ⟨ka,lb⟩
    obtain ⟨d,k,v,lt⟩ := facts _ _ h
    exact Zone.stop_at_meeting (fun g => v (u d k g)) lt (best _ h)
  refine ⟨p,i,q,j,n,s,eq,?_⟩
  intro a ea
  rcases mem_symmDiff.mp ea with ⟨z,v⟩|⟨z,v⟩
  · exact mem_filter.mpr ⟨sub z, le_antisymm
      (le_of_not_gt fun g => v (mem_filter.mpr ⟨sub z,g⟩)) (hold _ _ l z)⟩
  obtain ⟨b,g⟩ := mem_filter.mp z
  exact (g.not_ge ((hold _ _ (mem_sdiff.mpr ⟨b,v⟩) r).trans_eq eq.symm)).elim

def interpretations (f : Wires α) (A : Finset α) (s w : ℝ) :=
  (ties f A s w).powerset.image fun Y => Y ∆ region f A s w

def vertex (f : Wires α) (A : Finset α) (e : α × α) :=
  let r := f.meet e.1 e.2
  interpretations f A r (f.value e.1 r)

lemma count_vertex (c : Cap f A 4) (e : α × α) : (vertex f A e).card ≤ 16 := by
  unfold vertex interpretations
  dsimp only
  refine card_image_le.trans ?_
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (c _ _)

lemma vertex_hit (u : Set.InjOn f.speed ↑A) (i : p ∈ A) (j : q ∈ A) (ne : p ≠ q)
    (eq : f.value p s = f.value q s)
    (h : X ∆ region f A s (f.value p s) ⊆ ties f A s (f.value p s)) :
    X ∈ vertex f A (p,q) := by
  have l := meet_unique (show f.speed p ≠ f.speed q from fun a => ne (u i j a)) eq
  change X ∈ interpretations f A (f.meet p q) _
  rw [l]
  exact mem_image.mpr ⟨_,mem_powerset.mpr h,symmDiff_left_involutive _ _⟩

end
end OrchardRoots.Belt

#print axioms OrchardRoots.Belt.at_vertex
#print axioms OrchardRoots.Belt.count_vertex
#print axioms OrchardRoots.Belt.vertex_hit
