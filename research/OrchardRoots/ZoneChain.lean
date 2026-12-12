import ZoneWires

/-!
# Charging a shallow crossing in a nested family to its last inserted endpoint
-/

namespace OrchardRoots.Zone
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {A B H L R U V : Finset α} {𝓑 : Finset (Finset α)}
  {p q a b : α} {s t r w : ℝ} {m k d : ℕ}
variable {f : Wires α}
open Wires


def Covers (P : Finset (α × α)) (p q : α) : Prop :=
  (p,q) ∈ P ∨ (q,p) ∈ P

variable {P Q : Finset (α × α)}

lemma Covers.weaken (e : Covers P p q) (sub : P ⊆ Q) : Covers Q p q := e.imp (fun h => sub h) (fun h => sub h)

lemma Covers.symm (e : Covers P p q) : Covers P q p := Or.symm e

def Nested (𝓑 : Finset (Finset α)) :=
  ∀ B ∈ 𝓑, ∀ H ∈ 𝓑, B ⊆ H ∨ H ⊆ B

lemma first_at (c : Nested 𝓑) (sub : ∀ B ∈ 𝓑, B ⊆ A) (p : α) :
    ∃ L ⊆ A, (∀ B ∈ 𝓑, p ∈ B → p ∈ L ∧ L ⊆ B) ∧ (L ∈ 𝓑 ∨ L = ∅) := by
  rcases (𝓑.filter fun B => p ∈ B).eq_empty_or_nonempty with j|j
  · refine ⟨∅,empty_subset _,fun B hb bp => ?_,Or.inr rfl⟩
    have k : B ∈ 𝓑.filter (fun S => p ∈ S) := mem_filter.mpr ⟨hb,bp⟩
    rw [j] at k
    exact (notMem_empty _ k).elim
  obtain ⟨L,e,sm⟩ := exists_min_image _ card j
  obtain ⟨l,a⟩ := mem_filter.mp e
  refine ⟨L,sub _ l,?_,Or.inl l⟩
  intro B b z
  refine ⟨a,(c L l B b).elim id (fun h => ?_)⟩
  exact (eq_of_subset_of_card_le h (sm _ (mem_filter.mpr ⟨b,z⟩))).ge

def stars (f : Wires α) (k : ℕ) (A : Finset α) (L : α → Finset α) :=
  A.biUnion fun p => ((L p).filter (f.Hit (L p) k p)).image fun q => (p,q)

lemma stars_bound {L : α → Finset α} (u : ∀ p ∈ A, Set.InjOn f.speed ↑(L p)) :
    (stars f k A L).card ≤ A.card * (2*k) :=
  card_biUnion_le_card_mul _ _ _ fun p e =>
    card_image_le.trans (at_most (u p e) p k)

lemma in_stars {L : α → Finset α} (h : f.Hit B k p q) (e : p ∈ A)
    (b : L p ⊆ B) (i : p ∈ L p) (j : q ∈ L p) :
    (p,q) ∈ stars f k A L :=
  mem_biUnion.mpr ⟨p,e,mem_image.mpr ⟨q,mem_filter.mpr ⟨j,h.restrict b i j⟩,rfl⟩⟩

lemma chain_cover (u : Set.InjOn f.speed ↑A) (c : Nested 𝓑)
    (sub : ∀ B ∈ 𝓑, B ⊆ A) (k : ℕ) :
    ∃ P : Finset (α × α), P.card ≤ A.card * (2*k) ∧
      ∀ B ∈ 𝓑, ∀ p q, f.Hit B k p q → Covers P p q := by
  choose L sa first mem using first_at c sub
  refine ⟨stars f k A L, stars_bound (fun p _ => u.mono (coe_subset.mpr (sa p))),?_⟩
  intro B b p q h
  obtain ⟨t,a⟩ := show ∃ t, f.Small B k p q t from h
  obtain ⟨i,l⟩ := first p B b a.1
  obtain ⟨j,m⟩ := first q B b a.2.1
  have r (p) (hp : p ∈ L p) : L p ∈ 𝓑 :=
    (mem p).resolve_right (fun e => notMem_empty p (e ▸ hp))
  rcases c _ (r p i) _ (r q j) with e|e
  · exact Or.inr (in_stars h.flip (sub _ b a.2.1) m j (e i))
  exact Or.inl (in_stars h (sub _ b a.1) l i (e j))

lemma union_small (c : Nested 𝓑) (sz : ∀ B ∈ 𝓑, B.card ≤ k) :
    (𝓑.biUnion id).card ≤ k := by
  rcases 𝓑.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨B,e,max⟩ := exists_max_image _ card h
  refine le_trans (card_le_card ?_) (sz _ e)
  intro p a
  obtain ⟨L,l,j⟩ := mem_biUnion.mp a
  exact ((c _ l _ e).elim id (fun g => (eq_of_subset_of_card_le g (max _ l)).ge)) j

end
end OrchardRoots.Zone

#print axioms OrchardRoots.Zone.chain_cover
#print axioms OrchardRoots.Zone.union_small
