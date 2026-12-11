import FourCells

/-! The two incidence arguments used for three simultaneous joins.
Homogeneous coordinates over any field. No division by affine chart
coordinates, and the third join is allowed to collapse at specialization. -/
namespace OrchardRoots.Triples
open Matrix
variable {K : Type*} [Field K]
local notation "Vec" => (Fin 3 → K)

private lemma parallel {u v : Vec} (hu : u ≠ 0) (h : u ⨯₃ v = 0) :
    ∃ a : K, a • u = v := by
  by_contra! hn
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr
    ((LinearIndependent.pair_iff' hu).mpr hn)) h

/-- A line through two different projective points is unique up to scale. -/
lemma line_unique {r s u v : Vec} (hrs : r ⨯₃ s ≠ 0) (hu : u ≠ 0)
    (ur : u ⬝ᵥ r = 0) (us : u ⬝ᵥ s = 0) (vr : v ⬝ᵥ r = 0) (vs : v ⬝ᵥ s = 0) :
    ∃ a : K, a • u = v := by
  have h (m : Vec) (mr : m ⬝ᵥ r = 0) (ms : m ⬝ᵥ s = 0) : (r ⨯₃ s) ⨯₃ m = 0 := by
    rw [cross_cross_eq_smul_sub_smul, dotProduct_comm r m, dotProduct_comm s m,
      mr, ms, zero_smul, zero_smul, sub_self]
  obtain ⟨b,hb⟩ := parallel hrs (h v vr vs)
  apply parallel hu
  rw [← hb, map_smul, ← cross_anticomm, h u ur us, neg_zero, smul_zero]

/-- Fix z₁ = p and vary z₃ over two distinct points on the same fiber.
Use two choices of the x list. If the second x in the second list avoids
the second-to-third join of the first list, the second z cannot be off
the first join in both lists for both choices. -/
theorem transverse (a b h q r : Fin 2 → Vec) (p : Vec)
    (split : r 0 ⨯₃ r 1 ≠ 0)
    (separate : (b 0 ⨯₃ h 0) ⬝ᵥ b 1 ≠ 0)
    (proper : b 1 ⨯₃ h 1 ≠ 0)
    (inc : ∀ i, b i ⬝ᵥ (a i ⨯₃ p) = 0)
    (conc : ∀ i j, ((a i ⨯₃ p) ⨯₃ (b i ⨯₃ q j)) ⬝ᵥ (h i ⨯₃ r j) = 0) :
    ∃ i j, (a i ⨯₃ p) ⬝ᵥ q j = 0 := by
  by_contra! outside
  have force (i j : Fin 2) : (b i ⨯₃ h i) ⬝ᵥ r j = 0 := by
    rw [dotProduct_comm, triple_product_permutation]
    exact OrchardRoots.specialize_join _ _ _ _ _ _ (inc i) (outside i j) (conc i j)
  obtain ⟨d,hd⟩ := line_unique split proper (force 1 0) (force 1 1) (force 0 0) (force 0 1)
  apply separate
  rw [← hd, smul_dotProduct, dotProduct_comm, dot_self_cross, smul_zero]

/-- When both lists are collinear, the third point forces membership
of the second point on the specified line as well. -/
theorem collinear (a b h p q r : Vec) (pr : p ⨯₃ r ≠ 0)
    (bh : b ⨯₃ h ≠ 0)
    (bon : b ⬝ᵥ (a ⨯₃ p) = 0) (hon : h ⬝ᵥ (a ⨯₃ p) = 0)
    (qon : (p ⨯₃ r) ⬝ᵥ q = 0)
    (conc : ((a ⨯₃ p) ⨯₃ (b ⨯₃ q)) ⬝ᵥ (h ⨯₃ r) = 0) :
    (a ⨯₃ p) ⬝ᵥ q = 0 := by
  by_contra outside
  have hr : (b ⨯₃ h) ⬝ᵥ r = 0 := by
    rw [dotProduct_comm, triple_product_permutation]
    exact OrchardRoots.specialize_join _ _ _ _ _ _ bon outside conc
  obtain ⟨d,hd⟩ := line_unique bh bh (by rw [dotProduct_comm, dot_self_cross])
    (by rw [dotProduct_comm, dot_cross_self]) (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm])
  have ron : (a ⨯₃ p) ⬝ᵥ r = 0 := by rw [← hd, smul_dotProduct, hr, smul_zero]
  obtain ⟨e,he⟩ := line_unique pr pr (by rw [dotProduct_comm, dot_self_cross])
    (by rw [dotProduct_comm, dot_cross_self]) (by rw [dotProduct_comm, dot_cross_self]) ron
  apply outside
  rw [← he, smul_dotProduct, qon, smul_zero]

#print axioms transverse
#print axioms collinear
end OrchardRoots.Triples
