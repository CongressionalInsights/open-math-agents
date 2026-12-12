import ZoneLevel

/-!
# A linear number of bounded sets cover all shallow windows at one fixed wire
-/

namespace OrchardRoots.Zone
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {A B H L R U V : Finset α} {𝓑 : Finset (Finset α)}
  {p q a b : α} {s t r w : ℝ} {m k d : ℕ}
variable {f : Wires α}
open Wires


def first_level (f : Wires α) (A : Finset α) (k : ℕ) (d : α × α) :=
  let s := f.meet d.1 d.2
  pool f A k s (f.value d.1 s)

def rate (k : ℕ) := 2 + 4*k + 4*k^2

lemma inside_level (u : Set.InjOn f.speed ↑A) (hb : B ∈ f.sets A)
    (l : f.Small B k p q s) :
    f.below B s (f.value p s) ⊆ first_level f A k (p,q) := by
  have v : f.speed p ≠ f.speed q := fun e =>
    l.2.2.1 (u (in_sets hb l.1) (in_sets hb l.2.1) e)
  change _ ⊆ pool f A k (f.meet p q) (f.value p (f.meet p q))
  rw [meet_unique v l.2.2.2.1]
  exact pool_sub hb l.2.2.2.2

/-- Start above zero at time t. At any other time s, cut that active set
from below, taking at most m wires. One family of linear size covers all
the resulting sets. The two times and the threshold may vary freely. -/
theorem shallow_windows (u : Set.InjOn f.speed ↑A) (c : Cap f A d) (m : ℕ) :
    ∃ 𝓗 : Finset (Finset α), 𝓗.card ≤ (A.card+1)*rate (m+d) ∧
      (∀ H ∈ 𝓗, H.card ≤ 2*(m+d)) ∧ ∀ t s w : ℝ,
      (f.below (f.act A t) s w).card ≤ m →
      ∃ H ∈ 𝓗, f.below (f.act A t) s w ⊆ H := by
  let k := m+d
  obtain ⟨P,b,cover⟩ := pair_cover u k
  let Q := (f.sets A).filter fun B => B.card ≤ m
  let Y := P.image (first_level f A k)
  let F := insert (∅ : Finset α) (Q ∪ Y)
  refine ⟨F,?_,?_,?_⟩
  · have q : Q.card ≤ 2*A.card+1 :=
      (card_filter_le ..).trans (f.active_count A)
    have p : Y.card ≤ A.card*(4*k) + (2*A.card+1)*(2*k^2) := card_image_le.trans b
    have l : F.card ≤ Q.card+Y.card+1 :=
      (card_insert_le ..).trans (Nat.add_le_add (card_union_le ..) le_rfl)
    change F.card ≤ (A.card+1)*(2+4*k+4*k^2)
    nlinarith
  · intro H h
    rcases mem_insert.mp h with z|w
    · simp [z]
    rcases mem_union.mp w with x|x
    · have t := (mem_filter.mp x).2
      omega
    obtain ⟨a,_,rfl⟩ := mem_image.mp x
    exact pool_size .. 
  intro t s w l
  let B := f.act A t
  have h := f.mem_sets A t
  rcases (f.below B s w).eq_empty_or_nonempty with g|g
  · exact ⟨∅,mem_insert_self ..,g.subset⟩
  by_cases sm : B.card ≤ m
  · exact ⟨B,mem_insert_of_mem (mem_union.mpr (Or.inl (mem_filter.mpr ⟨h,sm⟩))),filter_subset ..⟩
  have sub := in_sets h
  obtain ⟨p,q,a,e⟩ := supporting_pair (u.mono (coe_subset.mpr sub))
    (c.subset sub) g (lt_of_not_ge sm) l
  rcases cover _ h p q ⟨_,a⟩ with j|j
  · exact ⟨_,mem_insert_of_mem (mem_union.mpr (Or.inr (mem_image_of_mem _ j))),
      e.trans (inside_level u h a)⟩
  rw [a.2.2.2.1] at e
  exact ⟨_,mem_insert_of_mem (mem_union.mpr (Or.inr (mem_image_of_mem _ j))),
    e.trans (inside_level u h a.flip)⟩

end
end OrchardRoots.Zone

#print axioms OrchardRoots.Zone.shallow_windows
