import LayerFee

/-!
# A power tail for pairs with an observation far from their join
-/

namespace OrchardRoots.Glass
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Zone (Good Wires relative relative_value)
open Broad (seen along along_paint)
open Belt (dist triangle paint spot)
open OrchardRoots.Flow (visible)
open Spacing (join time tie)
open scoped symmDiff

variable {S A B X Y W : Finset ℝ²} {p q a c : ℝ²}
  {h b s t u v w z r : ℝ} {d n m H L R J M K C N : ℕ}
  {P Q : Finset (ℝ² × ℝ²)} {I : Finset ℝ}

def radius (J d H : ℕ) := J^3*d*H^2

def strays (S : Finset ℝ²) (h : ℝ) (d H R : ℕ) :=
  (S ×ˢ S).filter fun z => z.1 ≠ z.2 ∧
    ∃ X ⊆ S, compact S h d H X ∧ z.1 ∈ visible S h X d ∧ z.2 ∈ visible S h X d ∧
      R < dist X (join S h z.1 z.2)

lemma strays_stop (le : S.card ≤ R) : strays S h d H R = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨p,q⟩ i
  obtain ⟨_,_,X,v,_,_,_,g⟩ := mem_filter.mp i
  apply g.not_ge
  refine (distance ..).le.trans ((card_le_card ?_).trans le)
  intro a e
  exact (mem_symmDiff.mp e).elim (fun j => v j.1) (fun j => (mem_filter.mp j.1).1)

lemma split_strays (S : Finset ℝ²) (h : ℝ) (d H J : ℕ) :
    (strays S h d H (radius J d H)).card ≤ (layer S h d H (radius (2*J) d H)).card +
      (strays S h d H (radius (2*J) d H)).card := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  rintro ⟨p,q⟩ i
  obtain ⟨l,n,X,v,c,a,b,k⟩ := mem_filter.mp i
  rcases lt_or_ge (radius (2*J) d H) (dist X (join S h p q)) with e|e
  · exact mem_union_right _ (mem_filter.mpr ⟨l,n,X,v,c,a,b,e⟩)
  obtain ⟨ep,s,ps⟩ := mem_filter.mp a
  obtain ⟨eq,t,qt⟩ := mem_filter.mp b
  have h' : radius (2*J) d H = 8*radius J d H := by unfold radius;ring
  exact mem_union_left _ (mem_filter.mpr ⟨l,X,s,t,
    ⟨ep,eq,n,v,c,ps,qt,h'.le.trans (Nat.mul_le_mul_left _ k.le),e⟩⟩)

lemma balanced (g : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (dp : 0 < d) (hp : 0 < H) (jp : 7 ≤ J) :
    J*(layer S h d H (radius J d H)).card ≤ 4514080*S.card^2 := by
  have a : 0 < J := by omega
  have b : 224 ≤ J^3 := (by decide : 224 ≤ 7^3).trans (Nat.pow_le_pow_left jp 3)
  have l : 224*d ≤ radius J d H := (Nat.mul_le_mul_right _ b).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  have mp : 0 < J^2*d*H^2 := by positivity
  have x := layer_size g cap H dp l mp a
    (show radius J d H = J*(J^2*d*H^2) by unfold radius; ring)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (radius J d H)^2 by unfold radius; positivity)
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ x).trans_eq ?_
  unfold radius localFee
  ring

theorem strays_size (g : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (dp : 0 < d) (hp : 0 < H) (jp : 4 ≤ J) :
    J*(strays S h d H (radius J d H)).card ≤ 4514080*S.card^2 := by
  suffices ∀ b : ℕ, ∀ j : ℕ, 4 ≤ j → S.card ≤ b+j →
      j*(strays S h d H (radius j d H)).card ≤ 4514080*S.card^2 by
    exact this S.card J jp (by omega)
  intro b
  induction b with
  | zero =>
    intro j jh l
    have r : j ≤ j^3 := by simpa using (Nat.pow_le_pow_right (by omega : 0 < j)
      (by decide : 1 ≤ 3))
    have c : S.card ≤ radius j d H := (show S.card ≤ j by omega).trans
      ((r.trans (Nat.le_mul_of_pos_right _ dp)).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    rw [strays_stop c,card_empty,mul_zero]
    exact Nat.zero_le _
  | succ b ih =>
    intro j jh l
    have a := ih (2*j) (by omega) (by omega)
    have w := balanced g cap dp hp (by omega : 7 ≤ 2*j)
    have z := Nat.mul_le_mul_left (2*j) (split_strays S h d H j)
    rw [mul_add, mul_assoc 2 j] at z
    omega

end
end OrchardRoots.Glass

#print axioms OrchardRoots.Glass.strays_stop
#print axioms OrchardRoots.Glass.split_strays
#print axioms OrchardRoots.Glass.balanced
#print axioms OrchardRoots.Glass.strays_size
