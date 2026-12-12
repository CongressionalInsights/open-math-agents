import StarEdges

/-!
# At most one lost incidence per supporting wire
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
variable {E F : Finset Jump} {e i j : Jump} {A : Finset Cell}

lemma Arrayed.one_less (o : Arrayed S h V d B f) (a : p ∈ S) :
    (meetings V B h p).card ≤ 1+((jumps S V B h f).filter fun j => j.pen = p).card := by
  let A := meetings V B h p
  let E := (jumps S V B h f).filter fun j => j.pen = p
  rcases A.eq_empty_or_nonempty with empty|ne
  · change A.card ≤ 1+E.card
    rw [empty,card_empty]
    exact Nat.zero_le _
  obtain ⟨X,x,last⟩ := exists_max_image A (fun Y => f Y p) ne
  have s : A ⊆ {X} ∪ E.image Jump.src := by
    intro Y i
    by_cases eq : Y = X
    · exact mem_union_left _ (mem_singleton.mpr eq)
    have lo : f Y p < f X p := lt_of_le_of_ne (last Y i) (fun e => eq (o.unique i x e))
    let B' := A.filter fun Z => f Y p < f Z p
    obtain ⟨Z,z,low⟩ := exists_min_image B' (fun W => f W p) ⟨X,mem_filter.mpr ⟨x,lo⟩⟩
    obtain ⟨t,u⟩ := mem_filter.mp z
    have j : Step S V B h f ⟨p,Y,Z⟩ :=
      ⟨a,i,t,u,fun W e lt => low W (mem_filter.mpr ⟨e,lt⟩)⟩
    exact mem_union_right _ (mem_image.mpr ⟨⟨p,Y,Z⟩,mem_filter.mpr ⟨jumping.mpr j,rfl⟩,rfl⟩)
  refine (card_le_card s).trans ((card_union_le ..).trans ?_)
  rw [card_singleton]
  exact Nat.add_le_add_left card_image_le _

theorem Arrayed.cost (o : Arrayed S h V d B f) (rich : ∀ X ∈ V, k ≤ (visible S h X d).card) :
    V.card*k ≤ S.card+(jumps S V B h f).card := by
  let E := jumps S V B h f
  have start : V.card*k ≤ ∑ X ∈ V, (S.filter (hits B h X)).card := by
    rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum ?_
    intro X i
    refine (rich X i).trans (card_le_card ?_)
    exact fun p e => mem_filter.mpr ⟨(mem_filter.mp e).1,(o.star X i).covers p e⟩
  have reverse : (∑ X ∈ V, (S.filter (hits B h X)).card) =
      ∑ p ∈ S, (meetings V B h p).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (hits B h)
  have enough := sum_le_sum (s := S) (fun p i => o.one_less i)
  have pens : Set.MapsTo Jump.pen (↑E) (↑S) := fun _ i => (jumping.mp i).pen
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at enough
  rw [reverse] at start
  exact start.trans (enough.trans_eq (congrArg (S.card + ·) (card_eq_sum_card_fiberwise pens).symm))

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.Arrayed.one_less
#print axioms OrchardRoots.Shore.Arrayed.cost
