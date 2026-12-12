import RoofSeparation

/-!
# A uniform separator theorem for a convex cell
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

def Over (R : Finset Ray) (t w : ℝ) := ∀ a ∈ R, read a t < w

lemma inv (c : Ray) (t : ℝ) : read (-c) t = -read c t := by
  simp only [read,Prod.fst_neg,Prod.snd_neg]
  ring

lemma Sep.mono (h₀ : Sep R s w t h) (e : R ⊆ O) : Sep O s w t h := by
  obtain ⟨a,b,c⟩ := h₀
  exact ⟨a,e b,c⟩

lemma Sep.neg (h₀ : Sep R s (-w) t (-h)) : Sep (R.image Neg.neg) s w t h := by
  obtain ⟨a,b,c⟩ := h₀
  refine ⟨-a,mem_image_of_mem _ b,?_⟩
  rw [inv,inv]
  rcases c with ⟨l,r⟩|⟨l,r⟩
  · exact .inr ⟨by linarith,by linarith⟩
  exact .inl ⟨by linarith,by linarith⟩

lemma meet_unique (d : a.1 ≠ c.1) (g : read a s = read c s) (h : read a t = read c t) : s = t := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr d)
  unfold read at g h
  linear_combination g - h

theorem strip (c : incident A f) (inj : Set.InjOn (fun p => (f p).1) ↑A)
    (o : ∀ i ∈ T, under O (x i) (y i)) (l : ∀ i ∈ T, Over R (x i) (y i))
    (mp : 0 < m) (sz : A.card ≤ b*m) :
    ∃ (F : Finset Ray) (E : α → Finset α), F.card ≤ 2*number b ∧
      (∀ p, E p ⊆ A ∧ (E p).card ≤ 32*m) ∧
      ∀ i ∈ T, ∀ j ∈ T, ¬ Sep F (x i) (y i) (x j) (y j) →
        ∀ p ∈ A, read (f p) (x i) = y i →
          ∀ q ∈ A, read (f q) (x j) = y j → p ≠ q → q ∉ E p →
            ∃ r, read (f p) r = read (f q) r ∧ under O r (read (f p) r) ∧
              Over R r (read (f p) r) := by
  let g := fun p => -(f p)
  have c' : incident A g := by
    intro t w
    refine (card_le_card ?_).trans (c t (-w))
    intro p ep
    obtain ⟨h,a⟩ := mem_filter.mp ep
    unfold g at a
    rw [inv] at a
    exact mem_filter.mpr ⟨h,by rw [←a,neg_neg]⟩
  have o' (i) (e : i ∈ T) : under (R.image Neg.neg) (x i) (- y i) := by
    intro r er
    obtain ⟨a,u,rfl⟩ := mem_image.mp er
    rw [inv,neg_lt_neg_iff]
    exact l _ e a u
  obtain ⟨F,E,n,e,s⟩ := one_sided c o mp sz
  obtain ⟨G,D,v,d,t⟩ := one_sided c' o' mp sz
  refine ⟨F ∪ G.image Neg.neg,fun p => E p ∪ D p,?_,?_,?_⟩
  · rw [two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add n (card_image_le.trans v))
  · intro p
    refine ⟨union_subset (e p).1 (d p).1,(card_union_le ..).trans ?_⟩
    exact (Nat.add_le_add (e p).2 (d p).2).trans (by omega)
  intro i hi j hj no p ep pe q eq qe ne zero
  obtain ⟨r,tie,k⟩ := s i hi j hj (fun h => no (h.mono subset_union_left)) p ep pe q eq qe
    (fun h => zero (mem_union_left _ h))
  obtain ⟨u,tie',k'⟩ := t i hi j hj (fun h => no (h.neg.mono subset_union_right))
    p ep (by rw [show g p = -(f p) from rfl,inv,pe]) q eq
    (by rw [show g q = -(f q) from rfl,inv,qe]) (fun h => zero (mem_union_right _ h))
  unfold g at tie' k'
  rw [inv,inv,neg_inj] at tie'
  have same := meet_unique (show (f p).1 ≠ (f q).1 from fun z => ne (inj ep eq z)) tie' tie
  subst u
  refine ⟨r,tie,k,?_⟩
  intro a ea
  have z := k' _ (mem_image_of_mem Neg.neg ea)
  rwa [inv,inv,neg_lt_neg_iff] at z

end
end OrchardRoots.Roof

#print axioms OrchardRoots.Roof.strip
