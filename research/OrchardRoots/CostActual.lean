import AllCorners
import Specified

/-!
# A cubic is charged only for full triples of the prescribed family
-/

namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section

variable {I J : Type} {n m k K : ℕ} {A : Finset P} {B : Finset Triple}

def full (G : Curve) (a : Triple) := AllOn G a.1 a.2.1 a.2.2

def Rare (B : Finset Triple) (n K : ℕ) :=
  ∀ G : Curve, G ≠ 0 → G.totalDegree ≤ 3 → K * (B.filter (full G)).card ≤ n^2

lemma Rare.mono {B' : Finset Triple} {K' : ℕ} (av : Rare B n K) (sub : B' ⊆ B) (le : K' ≤ K) :
    Rare B' n K' := fun G g d =>
  (Nat.mul_le_mul le (card_le_card (filter_subset_filter _ sub))).trans (av G g d)

theorem JointCover.count {S : Finset J} {T : Set I}
    {p q r : I → P} (h : JointCover m T p q r)
    (cap : Capped A k) (an : A.card ≤ n) (av : Rare B n K)
    (f : J → I) (sub : ∀ a ∈ S, f a ∈ T)
    (mem : ∀ a ∈ S, p (f a) ∈ A ∧ r (f a) ∈ A)
    (realized : ∀ a ∈ S, (p (f a), q (f a), r (f a)) ∈ B)
    (inj : Set.InjOn (fun a => (p (f a),r (f a))) (↑S)) :
    K*S.card ≤ K*(m*n*k^2)+m*n^2 := by
  obtain ⟨F,nf,df,C,bl,good,cover⟩ := h
  let pair := fun a => (p (f a),r (f a))
  let U := S.filter fun a => pair a ∈ gridPairs A F
  let V := S.filter fun a => pair a ∉ gridPairs A F
  have u : U.card ≤ m*n*k^2 :=
    (card_le_card_of_injOn pair (show Set.MapsTo pair (↑U) (↑(gridPairs A F))
      from fun a ha => (mem_filter.mp ha).2)
      (inj.mono (coe_subset.mpr (filter_subset ..)))).trans (grid_count cap an nf df)
  let g := fun a => (p (f a), q (f a), r (f a))
  have subV : V ⊆ S := filter_subset ..
  have maps : Set.MapsTo g (↑V) (↑(C.biUnion fun G => B.filter (full G))) := by
    intro a ha
    obtain ⟨as',notin⟩ := mem_filter.mp ha
    rcases cover _ (sub _ as') with h|⟨G,hg,e⟩
    · exact False.elim (notin (mem_filter.mpr ⟨mem_product.mpr (mem a as'),h⟩))
    exact mem_biUnion.mpr ⟨G,hg,mem_filter.mpr ⟨realized _ as',e⟩⟩
  have vi : Set.InjOn g (↑V) := by
    intro a ha b hb e
    exact inj (subV ha) (subV hb) (congrArg (fun t : Triple => (t.1,t.2.2)) e)
  have v : K * V.card ≤ m*n^2 := by
    refine (Nat.mul_le_mul_left _ ((card_le_card_of_injOn _ maps vi).trans card_biUnion_le)).trans ?_
    rw [mul_sum]
    refine (sum_le_sum (g := fun _ => n^2)
      (fun i hi => av i (good i hi).1 (good i hi).2)).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ bl
  rw [← show U.card + V.card = S.card from
    card_filter_add_card_filter_not (fun a => pair a ∈ gridPairs A F),mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ u) v

end
end OrchardRoots.Local

#print axioms OrchardRoots.Local.JointCover.count
