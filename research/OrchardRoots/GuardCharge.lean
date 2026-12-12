import ShortGuard

/-!
# Counting charged pairs per separating mark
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

def charged (S : Finset ℝ²) (h : ℝ) (d H R : ℕ) (a : ℝ²) :=
  (S ×ˢ S).filter fun z => ∃ X s t, Observation S h d H R z.1 z.2 X s t ∧ bars h z.1 z.2 s t a

lemma charged_size (g : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (ea : a ∈ S) (H : ℕ) (dp : 0 < d) (le : d ≤ R) (rn : R ≤ 8*S.card)
    (mp : 0 < m) (jp : 0 < J) (e : R = J*m) :
    (charged S h d H R a).card*R ≤ 10*S.card*localFee R d H J m := by
  let f := relative h 1 a
  obtain ⟨I,b,k⟩ := Belt.representatives f S (dp.trans_le le)
  let V := fun t => window S h d H R a (f.act S t)
  have cv : charged S h d H R a ⊆ I.biUnion V := by
    rintro ⟨p,q⟩ i
    obtain ⟨u,X,s,t,o,r⟩ := mem_filter.mp i
    obtain ⟨z,l,w⟩ := k (time h a p)
    have id : f.act S (time h a p) = join S h a p := by
      ext x
      simp only [f,Zone.Wires.act,Spacing.join,seen,mem_filter,relative_value,one_mul,sub_pos]
    rw [id] at w
    exact mem_biUnion.mpr ⟨z,l,mem_filter.mpr ⟨u,X,s,t,o,r,w⟩⟩
  have x : (charged S h d H R a).card ≤ I.card * localFee R d H J m :=
    (card_le_card cv).trans (card_biUnion_le_card_mul _ _ _
      fun _ _ => window_size g cap ea _ dp le mp jp e)
  refine (Nat.mul_le_mul_right _ x).trans ?_
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ (by omega)

end
end OrchardRoots.Glass

#print axioms OrchardRoots.Glass.charged_size
