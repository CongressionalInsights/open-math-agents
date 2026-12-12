import OwnContact

/-!
# A different choice of point set and observation at every pivot
-/

namespace OrchardRoots.Vista
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Trio Ordered Marked position)
open Zone (Good budget)
open Gap (index)
open OneCurve (key serial group friends)
open Broad (collisions Conflict seen)
open Belt (dist triangle)
open OrchardRoots.Flow (visible)
open scoped symmDiff
variable {S X Y : Finset ℝ²} {T U : Finset Line} {p q a : ℝ²}
    {y x z : Line → ℝ²} {l j k : Line} {v : Line → ℝ} {u h w s t b c : ℝ}
    {d g m n C J K N : ℕ} {B A : Line → ℕ}

theorem few_views (C : ℕ) (cp : 0 < C) :
    ∃ N : ℕ, 0 < N ∧ ∀ {S : Finset ℝ²} {T : Finset Line} {d : ℕ} {h : ℝ}
      {y x z : Line → ℝ²} {X W : ℝ² → Finset ℝ²}, N*(d+1) ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) → Good S h → Trio S T y x z →
      (∀ a ∈ S, W a ⊆ S) → (∀ l ∈ T, x l ∈ visible (W (y l)) h (X (y l)) d) →
      C*T.card < S.card^2 := by
  obtain ⟨N,np,r⟩ := few_ordered (C*8) (by positivity)
  refine ⟨N*5,by positivity,?_⟩
  intro S T d h y x z X W big cap u tr sub obs
  have small : N*(d+4+1) ≤ S.card :=
    le_trans (Nat.mul_le_mul_left _ (show d+4+1 ≤ 5*(d+1) by omega)) (by rw [← mul_assoc];exact big)
  obtain ⟨v,o⟩ := History.any_shear tr.sub u
  choose! s near using
    (show ∀ l ∈ T, ∃ t, dist (X (y l)) (seen h (W (y l)) (x l) t) ≤ d from
      fun l e => (mem_filter.mp (obs _ e)).2)
  obtain ⟨U,ut,i,tagged,mass⟩ := take_tag T (tag X h v s y x)
  have t := OneCurve.restrict_trio tr ut
  have ord : Ordered S U h v := fun _ e => o _ (ut e)
  have a := r small cap u t ord (mul_ne_zero (turn_ne i.1) (turn_ne i.2.1))
    (mul_ne_zero (turn_ne i.1) (turn_ne i.2.2))
    (fun _ el => own_price t u ord cap sub (fun _ e => (mem_filter.mp (obs _ (ut e))).1)
      (fun _ e => near _ (ut e)) tagged el)
  rw [mul_assoc] at a
  exact (Nat.mul_le_mul_left _ mass).trans_lt a

lemma select (sub : ∀ l ∈ T, l ∈ four S)
    {A : Finset ℝ²} (hits : ∀ l ∈ T, ∃ p ∈ S, p ∈ l ∧ p ∈ A) :
    ∃ y x z, Trio S T y x z ∧ ∀ l ∈ T, x l ∈ A := by
  have choose (l) (el : l ∈ T) :
      ∃ y x z : ℝ², (y ∈ S ∧ y ∈ l) ∧ (x ∈ S ∧ x ∈ l) ∧ (z ∈ S ∧ z ∈ l) ∧
        x ≠ y ∧ z ≠ y ∧ x ≠ z ∧ x ∈ A := by
    obtain ⟨x,es,ex,root⟩ := hits l el
    let B := S.filter fun q => q ∈ l
    have bx : x ∈ B := mem_filter.mpr ⟨es,ex⟩
    have size : 1 < (B.erase x).card := by
      rw [card_erase_of_mem bx,show B.card = 4 from four_points (sub _ el)]
      decide
    obtain ⟨y,ey,z,ez,ne⟩ := one_lt_card.mp size
    obtain ⟨yx,by'⟩ := mem_erase.mp ey
    obtain ⟨zx,bz⟩ := mem_erase.mp ez
    exact ⟨y,x,z,mem_filter.mp by',⟨es,ex⟩,mem_filter.mp bz,yx.symm,ne.symm,zx.symm,root⟩
  choose! y x z q a b s t u v using choose
  exact ⟨y,x,z,⟨sub,q,a,b,s,t,u⟩,v⟩

theorem one_view (C : ℕ) (cp : 0 < C) :
    ∃ N : ℕ, 0 < N ∧ ∀ {S X : Finset ℝ²} {T : Finset Line} {d : ℕ} {h : ℝ},
      N*(d+1) ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → Good S h →
      (∀ l ∈ T, l ∈ four S) → (∀ l ∈ T, ∃ p ∈ S, p ∈ l ∧ p ∈ visible S h X d) →
      C*T.card < S.card^2 := by
  obtain ⟨N,np,r⟩ := few_views C cp
  refine ⟨N,np,?_⟩
  intro S X T d h big cap u sub met
  obtain ⟨_,_,_,tr,hit⟩ := select sub met
  exact r (W := fun _ => S) (X := fun _ => X) big cap u tr (fun _ _ => Subset.rfl) hit

end
end OrchardRoots.Vista

#print axioms OrchardRoots.Vista.few_views
#print axioms OrchardRoots.Vista.one_view
