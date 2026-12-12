import SweepActual

/-!
# Deleting old labels while retaining the entire chosen line
-/

namespace OrchardRoots.Sweep
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry

variable {S B D : Finset ℝ²} {T U : Finset Line} {C m R h : ℕ} {M : Finset ℕ} {L : Line}

structure Core (S : Finset ℝ²) (T : Finset Line) (R m : ℕ) (L : Line) (B : Finset ℝ²)
    (U : Finset Line) : Prop where
  sub : U ⊆ T
  here : L ∈ U
  dense : m^2 ≤ R*U.card
  sample : B ⊆ S
  size : B.card ≤ 13*m
  all : ∀ l ∈ U, l ∈ four B ∧ ∀ p ∈ S, p ∈ l → p ∈ B
  busy : ∀ p ∈ B, m ≤ R*(U.filter fun l => p ∈ l).card

lemma actual_core (g : Actual S T R m L) : ∃ B U, Core S T R m L B U := by
  obtain ⟨U,u,j,d,B,b,c,r,q⟩ := g
  exact ⟨B,U,u,j,d,b,c,r,q⟩

def free (D : Finset ℝ²) (l : Line) := ∀ q ∈ D, q ∉ l

lemma lost_at (sub : ∀ l ∈ U, l ∈ four B) {p : ℝ²} (hp : p ∉ D) :
    (U.filter fun l => p ∈ l).card ≤
      ((U.filter (free D)).filter fun l => p ∈ l).card + D.card := by
  let J := D.image (fun q => line[ℝ,p,q])
  have h : (U.filter fun l => p ∈ l) ⊆ ((U.filter (free D)).filter fun l => p ∈ l) ∪ J := by
    intro l hl
    obtain ⟨a,c⟩ := mem_filter.mp hl
    by_cases e : free D l
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨a,e⟩,c⟩)
    unfold free at e
    push Not at e
    obtain ⟨q,hq,j⟩ := e
    exact mem_union_right _ (mem_image.mpr
      ⟨q,hq,line_through (sub _ a) c j (fun b => hp (b ▸ hq))⟩)
  exact (card_le_card h).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_image_le _))

lemma lost_lines (sub : ∀ l ∈ U, l ∈ four B) (D : Finset ℝ²)
    (keep : ∀ l ∈ U, ∀ q ∈ D, q ∈ l → q ∈ B) :
    U.card ≤ (U.filter (free D)).card + D.card*B.card := by
  let star := fun p : ℝ² => U.filter fun l => p ∈ l
  have h : U ⊆ (U.filter (free D)) ∪ (D ∩ B).biUnion star := by
    intro l hl
    by_cases e : free D l
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,e⟩)
    unfold free at e
    push Not at e
    obtain ⟨q,hq,j⟩ := e
    exact mem_union_right _ (mem_biUnion.mpr ⟨q,mem_inter.mpr ⟨hq,keep l hl q hq j⟩,
      mem_filter.mpr ⟨hl,j⟩⟩)
  refine (card_le_card h).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_biUnion_le.trans ?_) _))
  have bound (p : ℝ²) (a : p ∈ D ∩ B) : (star p).card ≤ B.card := by
    have w := pencil_bound sub (mem_inter.mp a).2
    change 3*(star p).card ≤ B.card-1 at w
    omega
  exact (sum_le_sum bound).trans (by
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card inter_subset_left))

theorem Core.delete (g : Core S T R m L B U) (dis : free D L)
    (low : D.card*26*R ≤ m) (ds : D ⊆ S) :
    Core S T (2*R) m L (B \ D) (U.filter (free D)) := by
  have s := fun l hl => (g.all l hl).1
  refine ⟨(filter_subset ..).trans g.sub,mem_filter.mpr ⟨g.here,dis⟩,?_,
    sdiff_subset.trans g.sample,(card_le_card sdiff_subset).trans g.size,?_,?_⟩
  · have drop := lost_lines s D (fun l hl q hq => (g.all l hl).2 q (ds hq))
    have small : 2*R*(D.card*B.card) ≤ m^2 := calc
      _ ≤ 2*R*(D.card*(13*m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ g.size)
      _ = (D.card*26*R)*m := by ring
      _ ≤ m^2 := (Nat.mul_le_mul_right _ low).trans_eq (sq _).symm
    have z := (Nat.mul_le_mul_left 2 g.dense).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left R drop))
    rw [← mul_assoc,mul_add] at z
    omega
  · intro l hl
    obtain ⟨a,d⟩ := mem_filter.mp hl
    refine ⟨mem_after_restriction sdiff_subset (s l a) (fun p hp z =>
      mem_sdiff.mpr ⟨hp,fun q => d p q z⟩),?_⟩
    exact fun p hp z => mem_sdiff.mpr ⟨(g.all _ a).2 p hp z,fun q => d p q z⟩
  intro p hp
  obtain ⟨b,c⟩ := mem_sdiff.mp hp
  have z := (Nat.mul_le_mul_left 2 (g.busy p b)).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left R (lost_at s c)))
  rw [←mul_assoc,mul_add] at z
  have small : 2*R*D.card ≤ m := by
    have e : D.card*26*R = 13*(2*R*D.card) := by ring
    omega
  omega

end
end OrchardRoots.Sweep

#print axioms OrchardRoots.Sweep.lost_lines
#print axioms OrchardRoots.Sweep.Core.delete
