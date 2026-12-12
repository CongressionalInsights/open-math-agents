import OrderSign

/-!
# Sampling two orders of a small set of points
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

lemma cut_order (A : Finset ℝ²) (F : ℝ² → ℝ) (w : Roof.Narrow A F)
    (sz : A.card ≤ 22*R) (mp : 0 < m) (jp : 0 < J) (e : R = J*m) :
    ∃ (I : Finset ℝ) (Q : Finset (ℝ² × ℝ²)), I.card ≤ 23*J ∧ Q.card ≤ 88*R*m ∧
      ∀ p ∈ A, ∀ q ∈ A, (p,q) ∉ Q → ∃ u ∈ I, bounds (F p) u (F q) := by
  let D := A.image F
  obtain ⟨I,n,k⟩ := Roof.choose_cuts D mp
  have b : I.card ≤ 23*J := by
    have r : D.card ≤ 22*R := card_image_le.trans sz
    have c : m ≤ R := by rw [e];exact Nat.le_mul_of_pos_left _ jp
    apply Nat.le_of_mul_le_mul_right _ mp
    rw [mul_assoc,←e]
    omega
  let pairs := fun p => (Roof.group A D F m (F p)).image fun q => (p,q)
  have all (q) (eq : q ∈ A) : F q ∈ D := mem_image_of_mem _ eq
  have rate (p) (_ : p ∈ A) : (pairs p).card ≤ 4*m :=
    card_image_le.trans (Roof.group_size mp all w (F p))
  refine ⟨I,A.biUnion pairs,b,?_,?_⟩
  · exact ((card_biUnion_le_card_mul A pairs (4*m) rate).trans
      (Nat.mul_le_mul_right _ sz)).trans_eq (by ring)
  intro p ep q eq z
  have a : Band.bin D m (F p) ≠ Band.bin D m (F q) := by
    intro h
    exact z (mem_biUnion.mpr ⟨p,ep,mem_image.mpr ⟨q,mem_filter.mpr ⟨eq,h.symm⟩,rfl⟩⟩)
  rcases k _ (all p ep) _ (all q eq) a with ⟨u,i,l,r⟩|⟨u,i,l,r⟩
  · exact ⟨u,i,.inl ⟨l,r.le⟩⟩
  exact ⟨u,i,.inr ⟨l,r.le⟩⟩

theorem cut_grid (A : Finset ℝ²) (F G : ℝ² → ℝ) (w : Roof.Narrow A F) (v : Roof.Narrow A G)
    (sz : A.card ≤ 22*R) (mp : 0 < m) (jp : 0 < J) (e : R = J*m) :
    ∃ (D : Finset (ℝ × ℝ)) (Q : Finset (ℝ² × ℝ²)),
      D.card ≤ (23*J)^2 ∧ Q.card ≤ 176*R*m ∧
      ∀ p ∈ A, ∀ q ∈ A, (p,q) ∉ Q →
        ∃ z ∈ D, bounds (F p) z.1 (F q) ∧ bounds (G p) z.2 (G q) := by
  obtain ⟨I,P,k,i,c⟩ := cut_order A F w sz mp jp e
  obtain ⟨L,B,t,a,r⟩ := cut_order A G v sz mp jp e
  refine ⟨I ×ˢ L,P ∪ B,by rw [card_product,sq];exact Nat.mul_le_mul k t,?_,?_⟩
  · exact (card_union_le ..).trans ((Nat.add_le_add i a).trans_eq (by ring))
  intro p ep q eq g
  obtain ⟨u,l,f⟩ := c p ep q eq (fun j => g (mem_union_left _ j))
  obtain ⟨s,h,v⟩ := r p ep q eq (fun j => g (mem_union_right _ j))
  exact ⟨(u,s),mem_product.mpr ⟨l,h⟩,f,v⟩

end
end OrchardRoots.Glass

#print axioms OrchardRoots.Glass.cut_order
#print axioms OrchardRoots.Glass.cut_grid
