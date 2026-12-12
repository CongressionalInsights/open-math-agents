import RecordedLines

/-!
# Discard only centers with too large an individual list of excluded pairs
-/

namespace OrchardRoots.Frame
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Zone (Good)
open History (Ordered Marked)
open OrchardRoots.Flow (code view partners)
open Belt (dist triangle)
open Track (supports)
open Shift (Tests)
open Recover (length)
open scoped EuclideanGeometry symmDiff

variable {S A B W : Finset ℝ²} {T U V G I : Finset Line} {l k j : Line}
    {h : ℝ} {v : Line → ℝ} {y : Line → ℝ²} {f : Line → Fin 4 → ℝ²}
    {E F : Finset (Line × Line)} {H K L J M C d r N m n : ℕ}
    {D : Tests (Fin (length M))}

def overdraw (T : Finset Line) (E : Finset (Line × Line)) (L n : ℕ) :=
  T.filter fun l => ¬ Short T E L n l

lemma over_size (np : 0 < n) (c : C*L*E.card ≤ m*n) (T : Finset Line) :
    C*(overdraw T E L n).card ≤ m := by
  apply Nat.le_of_mul_le_mul_right _ np
  rw [mul_assoc]
  refine le_trans ?_ c
  rw [mul_assoc C]
  apply Nat.mul_le_mul_left
  let U := overdraw T E L n
  have e : ∑ l ∈ U, (T.filter fun k => (l,k) ∈ E).card =
      ((U ×ˢ T).filter fun p => p ∈ E).card := by
    rw [card_filter _ (U ×ˢ T),sum_product]
    exact sum_congr rfl fun _ _ => card_filter ..
  have z : U.card*n ≤ ∑ l ∈ U, L*(T.filter fun k => (l,k) ∈ E).card := by
    rw [←smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ (fun _ i => (lt_of_not_ge (mem_filter.mp i).2).le)
  rw [←mul_sum,e] at z
  exact z.trans (Nat.mul_le_mul_left _ (card_le_card fun _ i => (mem_filter.mp i).2))

lemma clean_part (ut : U ⊆ T) (c : S.card^2 ≤ C*U.card) (dp : 0 < d)
    (a : 4*C*L*E.card ≤ S.card^2*d^2) (b : 4*C*L*F.card ≤ S.card^2*d) :
    ∃ V ⊆ U, S.card^2 ≤ 2*C*V.card ∧ (∀ l ∈ V, Short T E L (d^2) l) ∧
      (∀ l ∈ V, Short T F L d l) := by
  let R := overdraw T E L (d^2)
  let P := overdraw T F L d
  have i : 4*C*R.card ≤ S.card^2 := over_size (by positivity) a T
  have j : 4*C*P.card ≤ S.card^2 := over_size dp b T
  let V := U \ (R ∪ P)
  have s : U.card ≤ V.card + (R.card + P.card) :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (card_union_le ..) _)
  have z := c.trans (Nat.mul_le_mul_left C s)
  rw [mul_add,mul_add] at z
  rw [mul_assoc 4] at i j
  have good (l) (e : l ∈ V) : Short T E L (d^2) l ∧ Short T F L d l := by
    obtain ⟨k,w⟩ := mem_sdiff.mp e
    exact ⟨of_not_not fun n => w (mem_union_left _ (mem_filter.mpr ⟨ut k,n⟩)),
      of_not_not fun n => w (mem_union_right _ (mem_filter.mpr ⟨ut k,n⟩))⟩
  exact ⟨V,sdiff_subset,by rw [mul_assoc 2];omega,fun _ e => (good _ e).1,fun _ e => (good _ e).2⟩

lemma locale_mass (z : Locale S T G W h v y d H) (roles : Roles S T f) :
    ∀ l ∈ G, ∀ i, f l i ∈ W := by
  intro l e i
  obtain ⟨k,r⟩ := roles.mark l (z.1 e) i
  exact (z.2.2.2.1 l e).2 _ k r

lemma Locale.more (g : Locale S V G W h v y d H) (sub : V ⊆ T) :
    Locale S T G W h v y d H :=
  ⟨g.1.trans sub,g.2⟩

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.over_size
#print axioms OrchardRoots.Frame.clean_part
#print axioms OrchardRoots.Frame.locale_mass
