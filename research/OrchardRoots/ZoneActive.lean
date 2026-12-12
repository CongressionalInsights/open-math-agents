import ZoneMixed

/-!
# Separating increasing and decreasing active wires
-/

namespace OrchardRoots.Zone
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {A B H L R U V : Finset α} {𝓑 : Finset (Finset α)}
  {p q a b : α} {s t r w : ℝ} {m k d : ℕ}
variable {f : Wires α}
open Wires


namespace Wires

def act (f : Wires α) (A : Finset α) (t : ℝ) := A.filter fun p => 0 < f.value p t
def pos (f : Wires α) (B : Finset α) := B.filter fun p => 0 < f.speed p
def neg (f : Wires α) (B : Finset α) := B.filter fun p => f.speed p ≤ 0

def sets (f : Wires α) (A : Finset α) :=
  A.powerset.filter fun B => ∃ t, f.act A t = B

lemma mem_sets (f : Wires α) (A : Finset α) (t : ℝ) : f.act A t ∈ f.sets A :=
  mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),t,rfl⟩

lemma in_sets (b : B ∈ f.sets A) : B ⊆ A :=
  mem_powerset.mp (mem_filter.mp b).1

lemma parts (f : Wires α) (B : Finset α) : f.pos B ∪ f.neg B = B := by
  ext p
  simp only [pos,neg,mem_union,mem_filter]
  exact ⟨fun e => e.elim And.left And.left,fun e =>
    (lt_or_ge 0 (f.speed p)).imp (fun h => ⟨e,h⟩) (fun h => ⟨e,h⟩)⟩

lemma pos_inc (f : Wires α) (A : Finset α) (u : s ≤ t) :
    f.pos (f.act A s) ⊆ f.pos (f.act A t) := by
  intro p hp
  obtain ⟨e,h⟩ := mem_filter.mp hp
  obtain ⟨a,z⟩ := mem_filter.mp e
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,z.trans_le
    (add_le_add_right (mul_le_mul_of_nonneg_right u h.le) _)⟩,h⟩

lemma neg_dec (f : Wires α) (A : Finset α) (u : s ≤ t) :
    f.neg (f.act A t) ⊆ f.neg (f.act A s) := by
  intro p hp
  obtain ⟨e,h⟩ := mem_filter.mp hp
  obtain ⟨a,z⟩ := mem_filter.mp e
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,z.trans_le
    (add_le_add_right (mul_le_mul_of_nonpos_right u h) _)⟩,h⟩

lemma nested (f : Wires α) (A : Finset α) :
    Nested ((f.sets A).image f.pos) ∧ Nested ((f.sets A).image f.neg) := by
  have actual (g : Finset α → Finset α) {B} (b : B ∈ (f.sets A).image g) :
      ∃ t, g (f.act A t) = B := by
    obtain ⟨U,e,rfl⟩ := mem_image.mp b
    obtain ⟨t,rfl⟩ := (mem_filter.mp e).2
    exact ⟨t,rfl⟩
  constructor
  · intro B b H h
    obtain ⟨s,rfl⟩ := actual _ b
    obtain ⟨t,rfl⟩ := actual _ h
    exact (le_total s t).imp (f.pos_inc A) (f.pos_inc A)
  intro B b H h
  obtain ⟨s,rfl⟩ := actual _ b
  obtain ⟨t,rfl⟩ := actual _ h
  exact (le_total t s).imp (f.neg_dec A) (f.neg_dec A)

def code (f : Wires α) (A B : Finset α) :=
  (f.pos B).card + (A.card - (f.neg B).card)

lemma same (f : Wires α) (A : Finset α) (l : s ≤ t)
    (e : f.code A (f.act A s) = f.code A (f.act A t)) :
    f.act A s = f.act A t := by
  have a := f.pos_inc A l
  have b := f.neg_dec A l
  have i := card_le_card a
  have j := card_le_card b
  have m : (f.neg (f.act A s)).card ≤ A.card :=
    card_le_card ((filter_subset ..).trans (filter_subset ..))
  unfold code at e
  have p := eq_of_subset_of_card_le a (by omega)
  have q := eq_of_subset_of_card_le b (by omega)
  exact (f.parts _).symm.trans ((congrArg₂ (· ∪ ·) p q.symm).trans (f.parts _))

theorem active_count (f : Wires α) (A : Finset α) :
    (f.sets A).card ≤ 2*A.card+1 := by
  rw [←card_range (2*A.card+1)]
  apply card_le_card_of_injOn (f.code A)
  · intro B b
    have i : (f.pos B).card ≤ A.card := card_le_card ((filter_subset ..).trans (in_sets b))
    exact mem_range.mpr (by unfold code; omega)
  intro B b H h g
  obtain ⟨s,rfl⟩ := (mem_filter.mp b).2
  obtain ⟨t,rfl⟩ := (mem_filter.mp h).2
  exact (le_total s t).elim (fun l => f.same A l g) (fun l => (f.same A l g.symm).symm)

end Wires

end
end OrchardRoots.Zone

#print axioms OrchardRoots.Zone.Wires.nested
#print axioms OrchardRoots.Zone.Wires.active_count
