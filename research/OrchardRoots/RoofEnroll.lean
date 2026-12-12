import RoofQuantiles

/-!
# A uniformly sparse relation controls all endpoint exceptions
-/

namespace OrchardRoots.Roof
open Finset
open scoped Classical
noncomputable section


variable {α β : Type} {A B : Finset α} {T U V : Finset β}
  {p q z : α} {i j : β} {k m n d b D M J K : ℕ} {s t u v w h : ℝ}

variable {a c e : Ray} {O R : Finset Ray} {f : α → Ray} {x y : β → ℝ}

variable {H L N : ℝ → ℝ} {r σ τ : ℝ}
variable {C I : Finset ℝ} {a₀ b₀ : α → ℝ} {g : ℝ → Ray}

open Band (bin)

def incident (A : Finset α) (f : α → Ray) :=
  ∀ t w, (A.filter fun p => read (f p) t = w).card ≤ 4

lemma narrow (e : ∀ p ∈ A, edge R (f p) (a₀ p))
    (i : incident A f) (u : Envelope R H) : Narrow A a₀ := by
  intro s
  refine (card_le_card ?_).trans (i s (H s))
  intro q eq
  obtain ⟨j,b⟩ := mem_filter.mp eq
  exact mem_filter.mpr ⟨j,by rw [←b];exact at_edge u (e q j)⟩

lemma qualify (lo : Narrow A a₀) (hi : Narrow A b₀)
    (mp : 0 < m) (sz : A.card ≤ b*m) :
    ∃ (C : Finset ℝ) (E : α → Finset α), C.card ≤ 2*b+1 ∧
      (∀ p, E p ⊆ A ∧ (E p).card ≤ 16*m) ∧
      ∀ p ∈ A, ∀ q ∈ A, q ∉ E p → Clear C (a₀ p) (b₀ p) (a₀ q) (b₀ q) := by
  let I := A.image a₀ ∪ A.image b₀
  have l (p) (e : p ∈ A) : a₀ p ∈ I := mem_union_left _ (mem_image_of_mem a₀ e)
  have r (p) (e : p ∈ A) : b₀ p ∈ I := mem_union_right _ (mem_image_of_mem b₀ e)
  obtain ⟨C,h,z⟩ := choose_cuts I mp
  have s : I.card ≤ A.card+A.card :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  have c : C.card ≤ 2*b+1 := by
    apply Nat.le_of_mul_le_mul_right _ mp
    rw [add_mul,one_mul,mul_assoc]
    omega
  let G := fun t => group A I a₀ m t ∪ group A I b₀ m t
  let E := fun p => G (a₀ p) ∪ G (b₀ p)
  have sub (t) : G t ⊆ A := union_subset (filter_subset ..) (filter_subset ..)
  have small (t) : (G t).card ≤ 4*m + 4*m := (card_union_le ..).trans
    (Nat.add_le_add (group_size mp l lo t) (group_size mp r hi t))
  have mark {t} (j : t ∈ I) (q) (e : q ∈ A) (n : q ∉ G t) :
      Apart C t (a₀ q) ∧ Apart C t (b₀ q) := by
    refine ⟨z _ j _ (l _ e) ?_,z _ j _ (r _ e) ?_⟩
    · exact fun h => n (mem_union_left _ (mem_filter.mpr ⟨e,h.symm⟩))
    exact fun h => n (mem_union_right _ (mem_filter.mpr ⟨e,h.symm⟩))
  refine ⟨C,E,c,?_,?_⟩
  · intro p
    refine ⟨union_subset (sub _) (sub _),(card_union_le ..).trans ?_⟩
    exact (Nat.add_le_add (small _) (small _)).trans (by omega)
  intro p e q i k
  obtain ⟨b',c'⟩ := mark (l _ e) q i (fun e => k (mem_union_left _ e))
  exact ⟨b',c',mark (r _ e) q i (fun e => k (mem_union_right _ e))⟩

end
end OrchardRoots.Roof

#print axioms OrchardRoots.Roof.narrow
#print axioms OrchardRoots.Roof.qualify
