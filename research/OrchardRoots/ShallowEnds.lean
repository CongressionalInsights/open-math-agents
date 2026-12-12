import Ceiling
import ShortArcs

/-!
# Bounding crossings in any union of shallow half-planes
-/

namespace OrchardRoots.Depth
open Finset
open scoped Classical
noncomputable section

open Zone (Wires)
open Zone.Wires

variable {α β γ : Type} {A B : Finset α} {T U V : Finset β} {R : Finset γ}
  {f : Wires α} {g : Wires γ} {x y : β → α} {v h : β → ℝ}
  {p q : α} {i j : β} {a b c : γ} {k m n d D : ℕ} {w s t z : ℝ}
  {P : ℝ → ℝ → Prop}

def Events (f : Wires α) (A : Finset α) (T : Finset β)
    (x y : β → α) (v h : β → ℝ) :=
  (∀ i ∈ T, x i ∈ A ∧ f.value (x i) (v i) = h i) ∧
  (∀ i ∈ T, y i ∈ A ∧ f.value (y i) (v i) = h i) ∧
  Set.InjOn (fun i => (x i,y i)) ↑T

lemma Events.restrict (e : Events f A T x y v h) (s : U ⊆ T) :
    Events f A U x y v h :=
  ⟨fun i a => e.1 i (s a),fun i a => e.2.1 i (s a),e.2.2.mono (fun _ a => s a)⟩

lemma covers_all (e : Events f A T x y v h) (up : Up P)
    (above : ∀ i ∈ T, reaches g R P v h i)
    (few : ∀ a ∈ R, (T.filter fun i => P (h i) (g.value a (v i))).card ≤ k) (m : ℕ) :
    m*T.card ≤ 4*A.card*m^2 + 2*A.card*k := by
  rcases R.eq_empty_or_nonempty with z|r
  · have z' : T = ∅ := eq_empty_iff_forall_notMem.mpr fun i a => by
      obtain ⟨b,c,_⟩ := above _ a
      simp [z] at c
    simp [z']
  choose L H good using shield f T g v h up r
  let D := A ×ˢ (univ : Finset Bool)
  let F := fun p : α × Bool => if p.2 then L p.1 else H p.1
  let C := fun i => D.filter fun p => P (h i) (g.value (F p) (v i))
  let u := fun p => g.speed (F p)
  have tops (p : α × Bool) : ∃ s, Top g R (F p) s := by
    unfold F
    split
    · exact (good _).1
    exact (good _).2.1
  have stored (p) : F p ∈ R := by
    obtain ⟨_,t⟩ := tops p
    exact t.1
  have arcC : IntervalFamily D u T C := by
    intro i _ p a q b z hz
    obtain ⟨d,l,k⟩ := mem_filter.mp hz
    obtain ⟨s,best⟩ := tops z
    refine mem_filter.mpr ⟨d,?_⟩
    rcases superior best (stored p) (stored q) l k (v i) with e|e
    · exact up.1 (mem_filter.mp a).2 e
    exact up.1 (mem_filter.mp b).2 e
  let lift := fun (i : β) (p : α) => (p,decide (P (h i) (g.value (L p) (v i))))
  have use (i) (hi : i ∈ T) (p) (z : p ∈ A ∧ f.value p (v i) = h i) :
      lift i p ∈ C i := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨z.1,mem_univ _⟩,?_⟩
    have both := (good p).2.2 i (mem_filter.mpr ⟨hi,z.2⟩) (above _ hi)
    by_cases a : P (h i) (g.value (L p) (v i))
    · simpa only [lift,F,decide_eq_true a,if_true] using a
    simp only [lift,F,decide_eq_false a,Bool.false_eq_true,if_false]
    exact both.resolve_left a
  have inj : Set.InjOn (fun i => (lift i (x i),lift i (y i))) ↑T := by
    intro i a j b t
    exact e.2.2 a b (congrArg (fun z => (z.1.1,z.2.1)) t)
  have w := charged (k := k) (b := m) arcC (fun _ _ => filter_subset ..)
    (fun i a => use i a _ (e.1 _ a)) (fun i a => use i a _ (e.2.1 _ a)) inj (by
      intro p _
      rw [show (fun a b : α × Bool => Classical.propDecidable (a = b)) =
          (inferInstance : DecidableEq (α × Bool)) from Subsingleton.elim ..]
      refine (card_le_card ?_).trans (few (F p) (stored p))
      intro i he
      obtain ⟨a,b⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨a,(mem_filter.mp b).2⟩)
  rw [show D.card = A.card*2 by simp [D]] at w
  exact w.trans_eq (by ring)

theorem shallow_ends (e : Events f A T x y v h) (up : Up P)
    (few : ∀ a ∈ R, (T.filter fun i => P (h i) (g.value a (v i))).card ≤ k) (m : ℕ) :
    m*(T.filter (reaches g R P v h)).card ≤ 4*A.card*m^2 + 2*A.card*k :=
  covers_all (e.restrict (filter_subset ..)) up (fun _ a => (mem_filter.mp a).2)
    (fun a b => (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (few a b)) m

end
end OrchardRoots.Depth

#print axioms OrchardRoots.Depth.covers_all
#print axioms OrchardRoots.Depth.shallow_ends
