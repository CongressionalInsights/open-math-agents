import RichBases
import OMAReductions.R_Green69_green_69_R5

/-!
# High Reidemeister energy forces a cubic
-/

namespace OrchardRoots.Web
open Motion Finset LatinTable
open scoped Classical
noncomputable section

theorem first_endpoint {k : ℕ} (hk : 0 < k) : First k := by
  intro C cp
  obtain ⟨E,M,ep,bases⟩ := rich_bases k (k+2) C cp
  let i : Fin (k+3) := 0
  let j : Fin (k+3) := ⟨1,by omega⟩
  let l : Fin (k+3) := ⟨2,by omega⟩
  obtain ⟨D,B,K,N,bp,kp,finish⟩ := endpoint (Fin (k+3)) k E i j l
    (fun e => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val e))
    (fun e => (by decide : (0:ℕ) ≠ 2) (congrArg Fin.val e))
    (fun e => (by decide : (1:ℕ) ≠ 2) (congrArg Fin.val e)) hk ep (by simp)
  refine ⟨D,B*(2*C),K,max M N,by positivity,kp,?_⟩
  intro A L S big planar av g mass
  obtain ⟨R,F,hF,dR,p,rich⟩ := bases ((le_max_left ..).trans big) planar g mass
  obtain ⟨x,z,y,s,o,base⟩ := aligned_table planar p hF
  obtain ⟨G,gd,U,ur,dU,reg⟩ := finish ((le_max_right ..).trans big) le_rfl
    (capped_of_green planar.cap) av o dR
  exact ⟨G,gd,S.filter fun a => a.base ∈ U,filter_subset ..,
    lift_bases (fun _ ht => rich _ (ur ht)) dU,fun a ha => by
      have e := reg a.base (mem_filter.mp ha).2
      change Regular G (x a.base 0) at e
      rw [base] at e
      exact e⟩

lemma energy_le_cubes {X Y Z : Type} (L : LatinTable X Y Z) : L.energy ≤ L.cubes.card := by
  rw [L.cubes_eq_sum]
  have h (q : Rows X) : L.weight q ≤ (L.witnesses q).card := by
    apply card_le_card
    intro b hb
    obtain ⟨hm,_,h₁,h₂⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hm,(mem_filter.mp h₁).2.2,(mem_filter.mp h₂).2.2⟩
  unfold LatinTable.energy
  refine (sum_le_sum_of_subset (filter_subset _ _)).trans (sum_le_sum fun q _ => ?_)
  rw [sq]
  exact Nat.mul_le_mul (h q) ((Nat.sub_le _ _).trans (h q))

theorem high_cubic (k : ℕ) (hk : 0 < k) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset P) (L : Latin), N ≤ A.card →
      Energy.Planar A k L → δ*(A.card:ℝ)^5 ≤ L.energy →
      ∃ T ⊆ A, c * A.card ≤ T.card ∧ Green69.OnCubic T := by
  obtain ⟨C,ch⟩ := exists_nat_gt δ⁻¹
  have pos : 0 < (C:ℝ) := (inv_pos.mpr hd).trans ch
  have q : (1:ℝ) ≤ C*δ := by rw [← div_le_iff₀ hd,one_div]; exact ch.le
  obtain ⟨K,N,kp,few⟩ := cubes_sparse (first_endpoint hk) C (by exact_mod_cast pos)
  have kpos : 0 < (K:ℝ) := by exact_mod_cast kp
  refine ⟨(K:ℝ)⁻¹,inv_pos.mpr kpos,N,?_⟩
  intro A L big planar many
  obtain ⟨S,cs,good⟩ := diagrams_of_cubes L
  have ds : (A.card:ℝ)^5 ≤ C*S.card := calc
    _ ≤ C*δ*(A.card:ℝ)^5 := le_mul_of_one_le_left (by positivity) q
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (many.trans (Nat.cast_le.mpr ((energy_le_cubes L).trans cs))) pos.le
  have no : ¬ avoids A A.card K 3 := fun av =>
    (few big planar av good).not_ge (by exact_mod_cast ds)
  unfold avoids at no
  push Not at no
  obtain ⟨F,nf,fd,h⟩ := no
  exact ⟨A.filter fun p => value F p = 0,filter_subset ..,
    (inv_mul_le_iff₀ kpos).mpr (by exact_mod_cast h.le),F,nf,fd,fun _ e => (mem_filter.mp e).2⟩

theorem r5_high : OMA.R_Green69_green_69_R5.H3 := by
  intro k hk γ c₃ c₄ η _ _ _ hη
  obtain ⟨c,hc,N,finish⟩ := high_cubic k (by omega) η hη
  refine ⟨c,hc,N,?_⟩
  intro A X Y Z T hn cap x y z xy xz yz sub _ col f g j
  dsimp only
  intro _ _ energy _
  let L : Latin := ⟨X,Y,Z,T,sub,f,g,j⟩
  refine finish A L hn ⟨cap,x,y,z,xy,xz,yz,col⟩ ?_
  unfold LatinTable.energy weight transitions link rows
  dsimp only [L]
  convert energy using 1
  congr! 20

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.first_endpoint
#print axioms OrchardRoots.Web.high_cubic
#print axioms OrchardRoots.Web.r5_high
