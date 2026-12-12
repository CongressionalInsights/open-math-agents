import Extension
import SingleSlot

/-!
# A single original pair rules out dense auxiliary alignments
-/

namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section

theorem aligned_slot (ι : Type) [Fintype ι] (k C : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hc : 0 < C) (m : k+3 ≤ Fintype.card ι) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {I : Type} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ A.card → Green69.AtMostOnLine k A → Table A S x z y s →
      A.card^2 ≤ C*S.card → ∃ L : Latin, Energy.Planar A k L ∧
        L.T ⊆ S.image (atSlot x z y i) ∧ A.card^5 ≤ K*L.cubes.card := by
  obtain ⟨d,B,N,bp,left⟩ := specified_endpoint ι k (C*k) i j l ij il jl hk (by positivity) m
  obtain ⟨d',B',N',_,right⟩ := specified_endpoint ι k B i j l ij il jl hk bp m
  obtain ⟨J,M,jp,finish⟩ := guided_cubes k (max d d') (B'*27)
  refine ⟨J,max (max N N') M,jp,?_⟩
  intro I A S x z y s big cap o mass
  have h := capped_of_green cap
  obtain ⟨U,us,le,rev⟩ := thin_reverse h o ij
  have mU : A.card^2 ≤ C*k*U.card :=
    mass.trans ((Nat.mul_le_mul_left _ le).trans_eq (mul_assoc ..).symm)
  obtain ⟨F,df,V,vu,mV,r⟩ :=
    left (by omega) le_rfl h (o.sub us) mU
  have hV := o.sub (vu.trans us)
  have revV : ReverseUnique V z y :=
    fun a ha b hb => rev a (vu ha) b (vu hb)
  obtain ⟨G,dg,W,wv,mW,t⟩ :=
    right (by omega) le_rfl h (reverse_table hV revV) mV
  have revW : ReverseUnique W z y :=
    fun a ha b hb => revV a (wv ha) b (wv hb)
  obtain ⟨T,tw,mt,L,planar,size,eq⟩ := slot_table cap (hV.sub wv) revW ij
  have mL : A.card^2 ≤ B'*27*L.T.card := by
    rw [size,mul_assoc]
    exact mW.trans (Nat.mul_le_mul_left _ mt)
  refine ⟨L,planar,eq.le.trans (image_mono _ (tw.trans (wv.trans (vu.trans us)))),
    finish (by omega) planar Subset.rfl mL
    (df.trans (le_max_left ..)) (dg.trans (le_max_right ..)) ?_⟩
  intro u hu
  rw [eq] at hu
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  exact ⟨r _ (wv (tw ha)),t _ (tw ha)⟩


/-- A cubic containing every mark of many of the actual joins at a chosen slot. -/
theorem covers_slot (ι : Type) [Fintype ι] (k C : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hc : 0 < C) (m : k+3 ≤ Fintype.card ι) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ {I : Type} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ A.card → Green69.AtMostOnLine k A → Table A S x z y s →
      A.card^2 ≤ C*S.card → Holds (S.image (atSlot x z y i)) A.card c := by
  obtain ⟨R,N,rp,slot⟩ := aligned_slot ι k C i j l ij il jl hk hc m
  obtain ⟨K,M,kp,few⟩ := few_cubes hk R rp
  refine ⟨(K:ℝ)⁻¹,by positivity,max N M,?_⟩
  intro I A S x z y s n cap o mass
  obtain ⟨L,g,t,high⟩ := slot ((le_max_left ..).trans n) cap o mass
  exact holds_of_fail kp fun av =>
    (few ((le_max_right ..).trans n) g (av.mono t le_rfl)).not_ge high

lemma upper_table {I ι : Type} {A : Finset P} {S : Finset I} {x z : I → ι → P}
    {y : I → P} {s : I → ι → ℝ} (o : Table A S x z y s) (i : ι) : S.card ≤ A.card^2 := by
  rw [sq,← card_product]
  refine card_le_card_of_injOn (fun a => (x a i,y a))
    (fun _ ha => mem_product.mpr ⟨o.mx _ ha i,o.my _ ha⟩) ?_
  intro a ha b hb e
  obtain ⟨u,v⟩ := Prod.mk.inj e
  exact o.pivot a ha b hb (o.sameX a ha b hb i u) v

open EuclideanGeometry

/-- A single original pair cannot be completed to a dense system of joins.
Only the pair in the chosen slot has to be drawn from the original configuration. -/
theorem no_completion (ι : Type) [Fintype ι] (k C d : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hc : 0 < C) (hd : 0 < d) (m : k+3 ≤ Fintype.card ι) :
    ∃ N : ℕ, ∀ {I : Type} {V : Finset ℝ²} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) → A.card ≤ d*V.card →
      Green69.AtMostOnLine k A → Table A S x z y s →
      (∀ a ∈ S, Fourth V (atSlot x z y i a)) → C*S.card < V.card^2 := by
  obtain ⟨R,N,rp,slot⟩ := aligned_slot ι k (d^2*C) i j l ij il jl hk (by positivity) m
  obtain ⟨M,few⟩ := few_extended_cubes d k (C^5*R) (by positivity)
  refine ⟨max M (C*N),?_⟩
  intro I V A S x z y s n h a cap o q
  by_contra! mass
  have small : V.card ≤ C*A.card := by
    have t : V.card^2 ≤ (C*A.card)^2 := by
      rw [mul_pow]
      exact mass.trans (Nat.mul_le_mul (by nlinarith : C ≤ C^2) (upper_table o i))
    by_contra! lt
    exact t.not_gt (Nat.pow_lt_pow_left lt (by decide))
  have an : N ≤ A.card := Nat.le_of_mul_le_mul_left
    ((le_max_right ..).trans (n.trans small)) hc
  have large : A.card^2 ≤ d^2*C*S.card := by
    have b := Nat.pow_le_pow_left a 2
    rw [mul_pow] at b
    rw [mul_assoc]
    exact b.trans (Nat.mul_le_mul_left _ mass)
  obtain ⟨L,g,t,high⟩ := slot an cap o large
  have tiny := few ((le_max_left ..).trans n) h a g (by
    intro u hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (t hu)
    exact q _ hb)
  apply tiny.not_ge
  rw [mul_assoc]
  exact (Nat.pow_le_pow_left small 5).trans (by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ high)

end
end OrchardRoots.Local

#print axioms OrchardRoots.Local.aligned_slot
#print axioms OrchardRoots.Local.covers_slot
#print axioms OrchardRoots.Local.no_completion
