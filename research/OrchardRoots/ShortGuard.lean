import PointWitness

/-!
# All pairs whose first crossing falls into one interval at a separator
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

def window (S : Finset ℝ²) (h : ℝ) (d H R : ℕ) (a : ℝ²) (Y : Finset ℝ²) :=
  (S ×ˢ S).filter fun z => ∃ X s t, Observation S h d H R z.1 z.2 X s t ∧
    bars h z.1 z.2 s t a ∧ dist (join S h a z.1) Y ≤ R

def localFee (R d H J m : ℕ) := 176*R*m + (23*J)^2*(53*R*d*H^2)

theorem window_size (g : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (ea : a ∈ S) (Y : Finset ℝ²) (dp : 0 < d) (le : d ≤ R)
    (mp : 0 < m) (jp : 0 < J) (e : R = J*m) :
    (window S h d H R a Y).card ≤ localFee R d H J m := by
  let A := Spacing.rays S h a Y (7*R)
  have sub : A ⊆ S := filter_subset ..
  have avoid : a ∉ A := fun i => (mem_filter.mp i).2.1 rfl
  have sz : A.card ≤ 22*R := (Spacing.rays_size g cap ea _ _).trans (by omega)
  obtain ⟨D,Q,n,k,b⟩ := cut_grid A _ _ (foot_narrow g cap ea sub avoid)
    (rate_narrow g a sub) sz mp jp e
  let V := fun z : ℝ × ℝ => watch S h d H R Y (test (relative h 1 a) z.1 z.2)
  have cv : window S h d H R a Y ⊆ Q ∪ D.biUnion V := by
    rintro ⟨p,q⟩ i
    obtain ⟨_,X,s,t,x,c,j⟩ := mem_filter.mp i
    change Observation S h d H R p q X s t at x
    change bars h p q s t a at c
    change dist (join S h a p) Y ≤ R at j
    have w : dist X Y ≤ 4*R := (triangle _ _ _).trans
      ((Nat.add_le_add (foot_close g x ea c le) j).trans (by omega))
    have c' := c.swap g x.left x.right x.ne
    have r := foot_close g (x.swap g) ea c' le
    have left : p ∈ A := mem_filter.mpr ⟨x.left,c.other.symm,by omega⟩
    have right : q ∈ A := mem_filter.mpr ⟨x.right,c'.other.symm,
      (triangle _ X _).trans ((Nat.add_le_add ((Belt.flip ..).le.trans r) w).trans (by omega))⟩
    refine mem_union.mpr (or_iff_not_imp_left.mpr fun v => ?_)
    obtain ⟨z,l,f,b⟩ := b p left q right v
    have r' := face_near g x.left x.right ea c.other c'.other x.ne c x.nearLeft x.nearRight f b
    exact mem_biUnion.mpr ⟨z,l,mem_filter.mpr ⟨mem_product.mpr ⟨x.left,x.right⟩,
      X,x.small,mem_filter.mpr ⟨x.left,s,x.nearLeft⟩,
      mem_filter.mpr ⟨x.right,t,x.nearRight⟩,by omega,r'⟩⟩
  have c : (D.biUnion V).card ≤ D.card*(53*R*d*H^2) :=
    card_biUnion_le_card_mul _ _ _ fun _ _ => watch_size _ _ _ _ _ dp le
  exact (card_le_card cv).trans ((card_union_le ..).trans
    (Nat.add_le_add k (c.trans (Nat.mul_le_mul_right _ n))))

end
end OrchardRoots.Glass

#print axioms OrchardRoots.Glass.window_size
