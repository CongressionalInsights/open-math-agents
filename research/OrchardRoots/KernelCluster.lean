import EqualKernels

/-!
# A large set of original lines where every nonpivot point has the same kernel
-/

namespace OrchardRoots.Freeze
open Finset Motion MvPolynomial Balance
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four Core)
open History (Trio)

variable {S B : Finset ℝ²} {T U : Finset Sweep.Line} {x y z : Sweep.Line → ℝ²}
  {L : Sweep.Line} {m C M r : ℕ} {D : Finset (Rule (Fin r))}
variable {Y : Finset ℝ²} {a : Fin r → ℝ} {p : ↥B} {H : Sweep.Line}

lemma common_pairs {I X K : Type} {n : ℕ} (A : Finset X) (T : Finset I)
    (x z : I → X) (key : X → K) (ne : T.Nonempty)
    (xn : ∀ l ∈ T, x l ∈ A) (zn : ∀ l ∈ T, z l ∈ A) (an : A.card ≤ n)
    (uniq : ∀ u ∈ T, ∀ v ∈ T, x u = x v → z u = z v → u = v)
    (same : ∀ l ∈ T, key (x l) = key (z l)) :
    ∃ b, ∃ V ⊆ T, T.card^2 ≤ n^2*V.card ∧ ∀ l ∈ V, key (x l) = b := by
  obtain ⟨j,_,V,s,m,p⟩ := many_neighbors x z ne
    ((card_le_card (image_subset_iff.mpr xn)).trans an)
    ((card_le_card (image_subset_iff.mpr zn)).trans an) uniq
  refine ⟨key j,V,s,m,?_⟩
  intro l hl
  obtain ⟨t,ht,e,g⟩ := p _ hl
  rw [←e,same t ht,g]

lemma choose_nonpivot (sub : ∀ l ∈ U, l ∈ four B) (ys : Y ⊆ B)
    (hit : ∀ l ∈ U, touches Y l) :
    ∃ x y z, Trio B U y x z ∧ ∀ l ∈ U, y l ∈ Y := by
  have one (l) (hl : l ∈ U) :
      ∃ p q s, p ∈ B ∧ p ∈ l ∧ q ∈ Y ∧ q ∈ l ∧ s ∈ B ∧ s ∈ l ∧ p ≠ q ∧ s ≠ q ∧ p ≠ s := by
    obtain ⟨q,hq,ql⟩ := hit l hl
    let A := B.filter fun p => p ∈ l
    have size : A.card = 4 := four_points (sub _ hl)
    have m : q ∈ A := mem_filter.mpr ⟨ys hq,ql⟩
    obtain ⟨p,hp,s,hs,e⟩ := one_lt_card.mp (show 1 < (A.erase q).card by
      rw [card_erase_of_mem m,size];decide)
    obtain ⟨pq,pb⟩ := mem_erase.mp hp
    obtain ⟨sq,sb⟩ := mem_erase.mp hs
    exact ⟨p,q,s,(mem_filter.mp pb).1,(mem_filter.mp pb).2,hq,ql,
      (mem_filter.mp sb).1,(mem_filter.mp sb).2,pq,sq,e⟩
  choose! x y z h using one
  refine ⟨x,y,z,⟨sub,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;> intro l hl <;>
    obtain ⟨p,j,q,k,s,t,e,f,b⟩ := h l hl
  · exact ⟨ys q,k⟩
  · exact ⟨p,j⟩
  · exact ⟨s,t⟩
  · exact e
  · exact f
  · exact b
  exact q

theorem cluster (sub : ∀ l ∈ U, l ∈ four B) (ys : Y ⊆ B)
    (hit : ∀ l ∈ U, touches Y l) (fix : Fixes B Y a) (good : ∀ l ∈ U, Regular B a l)
    (size : B.card ≤ 13*m) (mp : 0 < m) (mass : m^2 ≤ 2*C*U.card) :
    ∃ K : Test B, ∃ V ⊆ U, m^2 ≤ (26*C)^2*V.card ∧ ∀ l ∈ V, Class B a Y K l := by
  obtain ⟨x,y,z,o,h⟩ := choose_nonpivot sub ys hit
  have xl (l) (hl : l ∈ U) : Other B l (y l) (x l) := ⟨(o.first _ hl).1,(o.first _ hl).2,o.xy _ hl⟩
  have zl (l) (hl : l ∈ U) : Other B l (y l) (z l) := ⟨(o.last _ hl).1,(o.last _ hl).2,o.zy _ hl⟩
  have same (l) (hl : l ∈ U) : kernelAt B a (x l) = kernelAt B a (z l) :=
    kernels (sub l hl) (good l hl) fix (h l hl) (o.pivot _ hl).1 (o.pivot _ hl).2
      (xl l hl) (zl l hl)
  obtain ⟨K,V,vs,q,t⟩ := common_pairs B U x z (kernelAt B a) (dense_nonempty mp mass)
    (fun _ l => (o.first _ l).1) (fun _ l => (o.last _ l).1) size
    (fun _ hl _ hj => o.unique hl hj) same
  refine ⟨K,V,vs,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < m^2 by positivity)
    calc
      _ = (m^2)^2 := by ring
      _ ≤ (2*C*U.card)^2 := Nat.pow_le_pow_left mass _
      _ = (2*C)^2*U.card^2 := mul_pow ..
      _ ≤ (2*C)^2*((13*m)^2*V.card) := Nat.mul_le_mul_left _ q
      _ = _ := by ring
  intro l hl
  have u := vs hl
  obtain ⟨b,hb⟩ := one_class (sub l u) (good l u) fix ys (hit l u)
  rwa [←t l hl,hb _ (h l u) (o.pivot _ u).2 _ (xl l u)]

end
end OrchardRoots.Freeze

#print axioms OrchardRoots.Freeze.cluster
