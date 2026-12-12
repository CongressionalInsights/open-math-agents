import SparseOrdering

/-!
# Linear many small lists of common regions for all short paths
-/

namespace OrchardRoots.Reach
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {F A B H L U V : Finset α} {x y z : α} {k m n d : ℕ}
variable {G : Roads α} {p q : Arc α} {P Q : Finset (Arc α)} {D : α → Finset α}


def forecast (D : α → Finset α) (F : Finset α) : ℕ → α → Finset α
  | 0, x => {x}
  | n+1, x => insert x ((D x ∩ F).biUnion (forecast D F n))

variable {r : α → ℕ}

lemma Order.size (o : Order G F F k r D) (n : ℕ) (i : x ∈ F) :
    (forecast D F n x).card ≤ (cap k+1)^n := by
  induction n generalizing x with
  | zero => simp [forecast]
  | succ n ih =>
    have a : (D x ∩ F).card ≤ cap k := (card_le_card inter_subset_left).trans (o.small _ i)
    rw [forecast]
    have p : 0 < (cap k+1)^n := by positivity
    have w := card_biUnion_le_card_mul (D x ∩ F) (forecast D F n) ((cap k+1)^n)
      fun _ j => ih (mem_inter.mp j).2
    refine (card_insert_le ..).trans ((Nat.add_le_add
      (w.trans (Nat.mul_le_mul_right _ a)) p).trans_eq ?_)
    rw [pow_succ];ring

lemma Order.predict (o : Order G F F k r D)
    (p : G.path x y H) (sub : H ⊆ F) (short : H.card ≤ k)
    (min : ∀ z ∈ H, r y ≤ r z) (d : H.card ≤ n) : y ∈ forecast D F n x := by
  induction n generalizing x H with
  | zero => exact ((card_pos.mpr ⟨x,G.start p⟩).not_ge d).elim
  | succ n ih =>
    rw [forecast]
    by_cases e : x = y
    · exact mem_insert.mpr (Or.inl e.symm)
    obtain ⟨z,a,b,u⟩ := o.hit _ (sub (G.start p)) _ (sub (G.finish p)) e
      (min _ (G.start p)) H sub short p
    obtain ⟨L,l,out,q⟩ := G.cut (G.rev p) u b
    have h := card_lt_card (show L ⊂ H from ⟨l,fun i => out (i (G.start p))⟩)
    have w := ih (G.rev q) (l.trans sub) (by omega) (fun i e => min i (l e)) (by omega)
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨z,mem_inter.mpr ⟨a,sub u⟩,w⟩)

theorem short_lists (sp : Sparse G F) (k : ℕ) :
    ∃ W : α → Finset α, (∀ x ∈ F, (W x).card ≤ (cap k + 1)^k) ∧
      ∀ {x y H}, G.path x y H → H ⊆ F → H.card ≤ k →
        ∃ z ∈ H, z ∈ W x ∧ z ∈ W y := by
  obtain ⟨r,D,o⟩ := ordering sp k Subset.rfl
  refine ⟨forecast D F k,fun x i => o.size k i,?_⟩
  intro x y H p sub small
  obtain ⟨z,j,low⟩ := exists_min_image H r ⟨x,G.start p⟩
  have both {a b} (q : G.path a b H) : z ∈ forecast D F k a := by
    by_cases e : z = b
    · subst b
      exact o.predict q sub small low small
    obtain ⟨B,t,_,w⟩ := G.cut q j e
    have le := (card_le_card t).trans small
    exact o.predict w (t.trans sub) le (fun _ h => low _ (t h)) le
  exact ⟨z,j,both p,both (G.rev p)⟩

end
end OrchardRoots.Reach

#print axioms OrchardRoots.Reach.short_lists
