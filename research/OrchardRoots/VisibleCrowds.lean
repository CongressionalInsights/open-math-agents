import SeparatedSites

/-!
# Covering large observations by separated centers or denser observations
-/

namespace OrchardRoots.Shore
open Finset
open scoped Classical
noncomputable section

open scoped EuclideanGeometry symmDiff
open Zone (Good relative relative_value)
open Belt (dist triangle paint spot)
open Broad (along along_paint seen)
open OrchardRoots.Flow (visible)
open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
variable {V : Finset Cell} {S X Y Z W : Cell} {p q a z : ℝ²}
  {h s t u v w : ℝ} {d k m n r : ℕ} {B : Cell → Set ℝ²}
  {f : Cell → ℝ² → ℝ}

variable {U : Finset Cell} {l : ℕ}

lemma apart.insert (a : apart V d) (w : ∀ Y ∈ V, 100*d < dist X Y) :
    apart (insert X V) d := by
  intro Y i Z j ne
  rcases mem_insert.mp i with rfl|i₀
  · rcases mem_insert.mp j with rfl|j
    · exact (ne rfl).elim
    exact w Z j
  rcases mem_insert.mp j with rfl|j
  · rw [Belt.flip]
    exact w Y i₀
  exact a _ i₀ _ j ne

lemma centers (U : Finset Cell) (d : ℕ) :
    ∃ V ⊆ U, apart V d ∧ ∀ X ∈ U, ∃ Y ∈ V, dist X Y ≤ 100*d := by
  let F := U.powerset.filter fun V => apart V d
  have ne : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ i => (notMem_empty _ i).elim⟩⟩
  obtain ⟨V,i,best⟩ := exists_max_image F card ne
  obtain ⟨v,e⟩ := mem_filter.mp i
  have a := mem_powerset.mp v
  refine ⟨V,a,e,?_⟩
  intro X x
  by_contra! no
  have k := best (insert X V) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset x a),e.insert no⟩)
  have m : X ∉ V := fun y => by
    have p := no X y
    rw [Glass.distance,symmDiff_self] at p
    change 100*d < 0 at p
    omega
  rw [card_insert_of_notMem m] at k
  omega

def crowd (S : Cell) (h : ℝ) (d k : ℕ) :=
  (S ×ˢ S).filter fun p => ∃ X ⊆ S, k ≤ (visible S h X d).card ∧
    p.1 ∈ visible S h X d ∧ p.2 ∈ visible S h X d

lemma spread (w : dist X Y ≤ 100*d) : visible S h X d ⊆ visible S h Y (128*d) := by
  intro a i
  obtain ⟨p,t,u⟩ := mem_filter.mp i
  rw [Belt.flip] at w
  exact mem_filter.mpr ⟨p,t,(triangle _ X _).trans ((Nat.add_le_add w u).trans (by omega))⟩

lemma larger (S : Cell) (h : ℝ) (d : ℕ) : visible S h X d ⊆ visible S h X (128*d) := by
  intro a i
  obtain ⟨p,t,u⟩ := mem_filter.mp i
  exact mem_filter.mpr ⟨p,t,by omega⟩

theorem stopping (S : Cell) (h : ℝ) (d k : ℕ) :
    ∃ V, apart V d ∧ (∀ X ∈ V, k ≤ (visible S h X d).card) ∧
      (crowd S h d k).card ≤ V.card*(256*k)^2 + (crowd S h (128*d) (256*k)).card := by
  let U := S.powerset.filter fun X => k ≤ (visible S h X d).card ∧
    (visible S h X (128*d)).card < 256*k
  obtain ⟨V,u,a,w⟩ := centers U d
  let W := fun X => visible S h X (128*d)
  let Z := fun X => W X ×ˢ W X
  have small (X) (i : X ∈ V) : (Z X).card ≤ (256*k)^2 := by
    unfold Z
    rw [card_product,← sq]
    exact Nat.pow_le_pow_left (mem_filter.mp (u i)).2.2.le _
  refine ⟨V,a,(fun X i => (mem_filter.mp (u i)).2.1),?_⟩
  refine le_trans (card_le_card ?_) ((card_union_le (V.biUnion Z) _).trans
    (Nat.add_le_add (card_biUnion_le_card_mul _ _ _ small) le_rfl))
  intro p i
  obtain ⟨b,X,x,kx,r,s⟩ := mem_filter.mp i
  rcases lt_or_ge (W X).card (256*k) with stop|go
  · obtain ⟨Y,y,dxy⟩ := w X (mem_filter.mpr ⟨mem_powerset.mpr x,kx,stop⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨Y,y,mem_product.mpr ⟨spread dxy r,spread dxy s⟩⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨b,X,x,go,larger S h d r,larger S h d s⟩)

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.centers
#print axioms OrchardRoots.Shore.stopping
