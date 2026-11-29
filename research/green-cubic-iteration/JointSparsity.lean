import SegmentRatios
import BoardRatios

/-! Combine the two-parameter fiber bound with @kumagi's affine-ratio
sparsity theorem (Erdős 101 desk notes 350886–350888 and 351233–351234).
Each carrier has an ordered first and second mark. The third and fourth
marks have affine coordinates u and v relative to them. -/
namespace GreenIteration.Ratio
open Finset
open scoped Classical

/-- At bounded multiplicities of both shape parameters, the number of
distinct designated carriers is uniformly subquadratic. The signed gap
is v-u, the ratio of the directed segment from mark three to mark four
to the directed segment from mark one to mark two, in the same chart. -/
theorem joint_sparse {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℚ V]
    (k h : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, ∀ S : Finset V, N ≤ S.card →
      (∀ p q : V, (S.filter (fun x => x ∈ line[ℝ,p,q])).card ≤ 4) →
      ∀ {I : Type} (L : Finset I) (A B : I → V) (u v : I → ℝ)
        (K D : Finset ℝ), K.card ≤ k → D.card ≤ h →
      Set.InjOn (fun i => (B i,A i)) (L : Set I) →
      (∀ i ∈ L, A i ∈ S ∧ B i ∈ S ∧ u i • B i + (1-u i) • A i ∈ S ∧
        v i • B i + (1-v i) • A i ∈ S ∧ u i ≠ 0 ∧ u i ≠ 1 ∧ v i ≠ 0 ∧ v i ≠ u i ∧
        (v i-u i)/(v i*(1-u i)) ∈ K ∧ v i-u i ∈ D) →
      (L.card : ℝ) < δ*(S.card : ℝ)^2 := by
  classical
  obtain ⟨N,th⟩ := OMA101AffineRatioEnergy.bounded_ratios_sparse (V:=V) (2*k*h) hd
  refine ⟨N,?_⟩
  intro S hn cap I L A B u v K D hk hh distinct info
  let K' := K.erase 0
  obtain ⟨U,hU,all⟩ := joint_parameters K' D (fun _ hm => (mem_erase.mp hm).1)
  let W := (U.erase 0).erase 1
  let pt (i : I) := (B i,A i,u i • B i + (1-u i) • A i)
  let T := L.image pt
  have hW : W.card ≤ 2*k*h := by
    calc
      _ ≤ U.card := card_le_card ((erase_subset ..).trans (erase_subset ..))
      _ ≤ 2*K'.card*D.card := hU
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ ((card_le_card (erase_subset ..)).trans hk)) hh
  have wmem (i) (hi : i ∈ L) : u i ∈ W := by
    obtain ⟨_,_,_,_,nz,one,vz,vu,hr,hg⟩ := info i hi
    let r := (v i-u i)/(v i*(1-u i))
    have den := mul_ne_zero vz (sub_ne_zero.mpr one.symm)
    have reg : r ≠ 0 := div_ne_zero (sub_ne_zero.mpr vu) den
    have eq : r*((u i+(v i-u i))*(1-u i)) = v i-u i := by
      rw [show u i+(v i-u i) = v i by ring]
      exact div_mul_cancel₀ _ den
    exact mem_erase.mpr ⟨one,mem_erase.mpr ⟨nz,all r (mem_erase.mpr ⟨reg,hr⟩) _ hg _ eq⟩⟩
  have inj : Set.InjOn pt (L : Set I) := by
    intro i hi j hj eq
    exact distinct hi hj (congrArg (fun p : V × V × V => (p.1,p.2.1)) eq)
  have bound := th S hn cap T W hW (fun t ht => by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact ⟨(info i hi).2.1,(info i hi).1,(info i hi).2.2.1⟩)
    (fun a ha => ⟨(mem_erase.mp (mem_erase.mp ha).2).1,(mem_erase.mp ha).1⟩)
    (fun t ht => by obtain ⟨i,hi,rfl⟩ := mem_image.mp ht; exact ⟨u i,wmem i hi,rfl⟩)
  simpa only [T,card_image_of_injOn inj] using bound

end GreenIteration.Ratio
#print axioms GreenIteration.Ratio.joint_sparse
