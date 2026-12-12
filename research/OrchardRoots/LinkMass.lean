import Diagrams

/-!
# The quadratic supply of pairs with many transitions
-/

namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial LatinTable
open scoped Classical
noncomputable section


variable {L : Latin} {n C D R : ℕ}

def sources (L : Latin) (w : P × P) :=
  (L.A ×ˢ L.A).filter fun x => L.link x.1 x.2 w.1 w.2

def largePairs (L : Latin) (n D : ℕ) :=
  (L.B ×ˢ L.B).filter fun w => n ≤ D * (sources L w).card

lemma cs {I : Type} (U : Finset I) (f : I → ℕ) :
    (∑ i ∈ U, f i)^2 ≤ U.card * ∑ i ∈ U, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) U 1 f

lemma all_links (L : Latin) :
    L.T.card^2 ≤ L.C.card * ∑ w ∈ L.B ×ˢ L.B, (sources L w).card := by
  let f (z : P) := L.T.filter fun x => x.2.2 = z
  have sz : L.T.card = ∑ z ∈ L.C, (f z).card :=
    card_eq_sum_card_fiberwise (f := fun x : Triple => x.2.2)
      (fun _ h => (mem_product.mp (mem_product.mp (L.sub h)).2).2)
  rw [sz]
  apply (cs _ _).trans
  apply Nat.mul_le_mul_left
  let H := L.C.sigma fun z => f z ×ˢ f z
  have h : (∑ z ∈ L.C, (f z).card^2) = H.card := by
    simp only [H,card_sigma,card_product,sq]
  rw [h,← card_sigma]
  let key := fun a : (Σ _ : P, Triple × Triple) =>
    (⟨(a.2.1.2.1,a.2.2.2.1),(a.2.1.1,a.2.2.1)⟩ : Σ _ : P × P, P × P)
  refine card_le_card_of_injOn key ?_ ?_
  · rintro ⟨z,⟨x,y,r⟩,a,b,s⟩ m
    simp only [mem_coe,H,Finset.mem_sigma,mem_product,mem_filter,f] at m
    obtain ⟨z0,⟨u,rfl⟩,v,e⟩ := m
    subst s
    have p := L.sub u
    have q := L.sub v
    simp only [mem_product] at p q
    exact Finset.mem_sigma.mpr ⟨mem_product.mpr ⟨p.2.1,q.2.1⟩,mem_filter.mpr
      ⟨mem_product.mpr ⟨p.1,q.1⟩,_,z0,u,v⟩⟩
  rintro ⟨z,⟨x,y,r⟩,a,b,s⟩ m ⟨t,⟨u,v,h⟩,c,d,g⟩ p e
  simp only [mem_coe,H,Finset.mem_sigma,mem_product,mem_filter,f] at m p
  obtain ⟨_,⟨m,rfl⟩,_,eq⟩ := m
  obtain ⟨_,⟨p,rfl⟩,_,eq'⟩ := p
  have k := congrArg Sigma.fst e
  have k' := congrArg (fun a : Σ _ : P × P, P × P => a.2) e
  change (y,b) = (v,d) at k
  change (x,a) = (u,c) at k'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj k'
  cases L.xy _ _ _ _ m p
  subst_vars
  rfl

lemma large_mass (b : L.B.card ≤ n) (c : L.C.card ≤ n) (np : 0 < n)
    (many : n^2 ≤ C*L.T.card) :
    n^3 ≤ 2*C^2 * ∑ w ∈ largePairs L n (2*C^2), (sources L w).card := by
  let f (w : P × P) := (sources L w).card
  let U := L.B ×ˢ L.B
  let G := largePairs L n (2*C^2)
  have a : n^3 ≤ C^2 * ∑ w ∈ U, f w := by
    apply le_of_mul_le_mul_left _ np
    calc
      _ = (n^2)^2 := by ring
      _ ≤ (C*L.T.card)^2 := Nat.pow_le_pow_left many _
      _ = C^2*L.T.card^2 := mul_pow ..
      _ ≤ C^2*(n * ∑ w ∈ U, f w) := Nat.mul_le_mul_left _
        ((all_links L).trans (Nat.mul_le_mul_right _ c))
      _ = _ := by ring
  have h : (2*C^2) * ∑ w ∈ U \ G, f w ≤ n^3 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _ ∈ U \ G, n := by
        apply sum_le_sum
        intro w hw
        obtain ⟨wm,wn⟩ := mem_sdiff.mp hw
        exact le_of_not_ge fun le => wn (mem_filter.mpr ⟨wm,le⟩)
      _ = (U \ G).card * n := by rw [sum_const,smul_eq_mul]
      _ ≤ U.card * n := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
      _ ≤ n^3 := by
        rw [show U.card = _ from card_product ..,pow_succ,sq]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul b b)
  rw [← sum_sdiff (show G ⊆ U from filter_subset ..),mul_add] at a
  change n^3 ≤ 2*C^2 * ∑ w ∈ G, f w
  rw [mul_assoc] at h ⊢
  omega

end
end OrchardRoots.Cross

#print axioms OrchardRoots.Cross.all_links
#print axioms OrchardRoots.Cross.large_mass
