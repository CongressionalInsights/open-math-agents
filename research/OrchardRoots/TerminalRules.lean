import ColorWeights

/-!
# A crossing count with forbidden pairs at the two ends
-/

namespace OrchardRoots.Shore
open Finset
open scoped Classical
noncomputable section

variable {α β ι : Type} {V U : Finset α} {P : Finset β} {E F : Finset ι}
    {A D : Finset (ι × ι)} {b r k m d n : ℕ} {e j : ι}

/-- A drawing with a required color at each end of each edge.
Two distinct wires can have conflicts at the terminals or away from them. -/
structure Sheet (α β ι : Type) where
  sites : Finset α
  pens : Finset β
  edges : Finset ι
  ends : ι → Finset α
  pen : ι → β
  ink : ι → α → Fin 4
  clashes : Finset (ι × ι)
  cuts : Finset (ι × ι)

def Sheet.pins (Z : Sheet α β ι) (p : ι × ι) := ({Z.pen p.1,Z.pen p.2} : Finset β)

def Sheet.vertices (Z : Sheet α β ι) (p : ι × ι) := Z.ends p.1 ∪ Z.ends p.2

def Sheet.Costed (Z : Sheet α β ι) :=
  ∀ U ⊆ Z.sites, ∀ F ⊆ Z.edges, (∀ e ∈ F, Z.ends e ⊆ U) →
    (∀ e ∈ F, ∀ j ∈ F, ∀ x ∈ Z.ends e, x ∈ Z.ends j → Z.ink e x = Z.ink j x) →
    (∀ e ∈ F, ∀ j ∈ F, (e,j) ∉ Z.clashes ∧ (e,j) ∉ Z.cuts) → F.card ≤ 3*U.card

structure Valid (Z : Sheet α β ι) : Prop where
  two : ∀ e ∈ Z.edges, (Z.ends e).card = 2
  site : ∀ e ∈ Z.edges, Z.ends e ⊆ Z.sites
  drawn : ∀ e ∈ Z.edges, Z.pen e ∈ Z.pens
  member : ∀ p ∈ Z.clashes ∪ Z.cuts, p.1 ∈ Z.edges ∧ p.2 ∈ Z.edges
  diff : ∀ p ∈ Z.clashes ∪ Z.cuts, Z.pen p.1 ≠ Z.pen p.2
  four : ∀ p ∈ Z.cuts, (Z.vertices p).card = 4
  cost : Z.Costed

variable {Z : Sheet α β ι}

lemma Valid.no_clash (ok : Valid Z) (u : U ⊆ Z.sites) (f : F ⊆ Z.edges)
    (live : ∀ e ∈ F, Z.ends e ⊆ U)
    (free : ∀ e ∈ F, ∀ j ∈ F, (e,j) ∉ Z.clashes ∧ (e,j) ∉ Z.cuts) :
    F.card ≤ 48 * U.card := by
  let accept := fun (g : U → Fin 4) (e : ι) => prescribed (Z.ends e) (extend U 0 g) (Z.ink e)
  have one (g : U → Fin 4) : (F.filter (accept g)).card ≤ 3*U.card := by
    apply ok.cost U u _ ((filter_subset ..).trans f)
      (fun _ i => live _ (mem_filter.mp i).1)
    · intro e i j k x a b
      exact ((mem_filter.mp i).2 x a).symm.trans ((mem_filter.mp k).2 x b)
    exact fun _ i _ j => free _ (mem_filter.mp i).1 _ (mem_filter.mp j).1
  have z := pay_colors U (0 : Fin 4) F Z.ends Z.ink (fun _ i => ok.two _ (f i)) live
  have h := Nat.mul_le_mul_left (4^2) (sum_le_sum (s := univ) (fun g _ => one g))
  unfold accept at h
  rw [z,paid_const] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^U.card by positivity)
  exact h.trans_eq (by ring)

def Sheet.onSites (Z : Sheet α β ι) (U : Finset α) :=
  keepOn Z.edges Z.ends U

def Sheet.near (Z : Sheet α β ι) (U : Finset α) :=
  keepOn Z.clashes (fun p => Z.ends p.1) U

def Sheet.far (Z : Sheet α β ι) (U : Finset α) :=
  keepOn Z.cuts Z.vertices U

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.Valid.no_clash
