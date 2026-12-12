import LinearEscape

/-!
# Taking a dense sample without a cheap cut
-/

namespace OrchardRoots.Broad
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Track (Busy supports star dense_restriction)
open Freeze (touches)
open Shift (Tests)
open Recover (Works length)
open Gap (step cost)

variable {S B Y Z W A : Finset ℝ²} {T U V N : Finset Line}
  {l k : Line} {p q : ℝ²} {m n i L R C H : ℕ}


def bill (m : ℕ) (B : Finset ℝ²) := m*B.card + B.card^2

structure Piece (S : Finset ℝ²) (T : Finset Line) (m R : ℕ)
    (B : Finset ℝ²) (U : Finset Line) : Prop where
  subset : B ⊆ S
  sub : U ⊆ T
  all : supports S B U
  nonempty : B.Nonempty
  mass : bill m B ≤ R*U.card
  least : ∀ W ⊆ B, ∀ V ⊆ U, supports S W V → W.card < B.card →
    R*V.card ≤ bill m W

theorem select_piece (sub : ∀ l ∈ T, l ∈ four S) (ne : S.Nonempty)
    (mass : bill m S ≤ R*T.card) :
    ∃ B U, Piece S T m R B U := by
  let F := (S.powerset ×ˢ T.powerset).filter fun a =>
    supports S a.1 a.2 ∧ a.1.Nonempty ∧ bill m a.1 ≤ R*a.2.card
  have t : (S,T) ∈ F := mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_powerset.mpr Subset.rfl,mem_powerset.mpr Subset.rfl⟩,
    fun l e => ⟨sub l e,fun _ i _ => i⟩,ne,mass⟩
  obtain ⟨⟨B,U⟩,a,best⟩ := exists_min_image F (fun x => x.1.card) ⟨_,t⟩
  obtain ⟨inF,w,e,n⟩ := mem_filter.mp a
  obtain ⟨d,g⟩ := mem_product.mp inF
  have bs : B ⊆ S := mem_powerset.mp d
  have ut : U ⊆ T := mem_powerset.mp g
  refine ⟨B,U,bs,ut,w,e,n,?_⟩
  intro W i V j h smaller
  by_contra! hi
  have vp := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hi)
  obtain ⟨l,el⟩ := card_pos.mp vp
  obtain ⟨p,ep,_⟩ := Track.third_point (h l el).1 0 0
  have k : (W,V) ∈ F := mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_powerset.mpr (i.trans bs),mem_powerset.mpr (j.trans ut)⟩,h,⟨p,ep⟩,hi.le⟩
  exact smaller.not_ge (best _ k)

def missed (U : Finset Line) (Y : Finset ℝ²) := U.filter fun l => ¬touches Y l
def across (U : Finset Line) (Y Z : Finset ℝ²) :=
  U.filter fun l => touches Y l ∧ touches Z l

lemma leftover (u : supports S B U) (s : B ⊆ S) (Y : Finset ℝ²) :
    supports S (B \ Y) (missed U Y) := by
  intro l el
  obtain ⟨e,h⟩ := mem_filter.mp el
  have k (p) (e' : p ∈ S) (i : p ∈ l) : p ∈ B \ Y :=
    mem_sdiff.mpr ⟨(u _ e).2 p e' i, fun w => h ⟨p,w,i⟩⟩
  exact ⟨mem_after_restriction sdiff_subset (u _ e).1 (fun p j => k p (s j)),k⟩

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.select_piece
#print axioms OrchardRoots.Broad.leftover
