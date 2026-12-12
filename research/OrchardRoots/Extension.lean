import FourRoot

/-!
# Four-point lines admit few completions, even with added points
-/

namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section


open EuclideanGeometry

lemma extend {A : Finset P} {S : Finset ℝ²} {d k : ℕ}
    (a : A.card ≤ d*S.card) (cap : Green69.AtMostOnLine k A)
    (h : NonCollinearFor 5 (S : Set ℝ²)) :
    ∃ U : Finset P, A ⊆ U ∧ S.card ≤ U.card ∧ U.card ≤ (d+1)*S.card ∧
      Green69.AtMostOnLine (k+4) U := by
  let B := S.image chart
  have bs : B.card = S.card := card_image_of_injective _ chart.injective
  refine ⟨A ∪ B,subset_union_left,bs.ge.trans (card_le_card subset_union_right),?_,?_⟩
  · rw [add_mul,one_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add a bs.le)
  intro T t col
  have sub : T ⊆ T ∩ A ∪ T ∩ B := by
    intro x hx
    rcases mem_union.mp (t hx) with j | j
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,j⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hx,j⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (cap _ inter_subset_right ?_) (cap_chart h Subset.rfl _ inter_subset_right ?_)))
  · exact col.subset (fun _ ht => (mem_inter.mp ht).1)
  exact col.subset (fun _ ht => (mem_inter.mp ht).1)

lemma scale_down {C d u n t e : ℕ} (dp : 0 < d) (a : u ≤ d*n)
    (lt : C*d^e*t < u^e) : C*t < n^e := by
  have b := lt.trans_le (Nat.pow_le_pow_left a e)
  rw [mul_pow,mul_comm C,mul_assoc] at b
  exact (mul_lt_mul_iff_right₀ (pow_pos dp e)).mp b

/-- A diagram must have a single marked pair at the base. All its other labels
can come from a different set, subject only to a line cap and a size bound. -/
theorem few_extended (d k C : ℕ) (cp : 0 < C) :
    ∃ N : ℕ, ∀ {S : Finset ℝ²} {A : Finset P} {L : Latin} {D : Finset Diagram},
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → A.card ≤ d*S.card →
      Energy.Planar A k L → (∀ a ∈ D, Fits L a) → (∀ a ∈ D, Fourth S a.base) →
      C*D.card < S.card^5 := by
  obtain ⟨K,N,kp,few⟩ := few_selected (by omega : 0 < k+4) (C*(d+1)^5) (by positivity)
  obtain ⟨M,rare⟩ := rare_four K kp
  refine ⟨max N M,?_⟩
  intro S A L D n h a g fit q
  obtain ⟨U,au,su,du,cap⟩ := extend a g.cap h
  have plan : Energy.Planar U (k+4) L := ⟨cap,g.rows.trans au,g.cols.trans au,
    g.out.trans au,g.one,g.two,g.three,g.col⟩
  let B := L.T.filter (Fourth S)
  have r : Rare B S.card K := rare ((le_max_right ..).trans n) h g (filter_subset ..)
    (fun _ ht => (mem_filter.mp ht).2)
  refine scale_down (by omega) du (few ((le_max_left ..).trans (n.trans su))
    plan fit (B := B) (fun _ ha => mem_filter.mpr ⟨(fit _ ha).near₀,q _ ha⟩) ?_)
  exact fun G j e => (r G j e).trans (Nat.pow_le_pow_left su 2)

theorem few_extended_cubes (d k C : ℕ) (cp : 0 < C) :
    ∃ N : ℕ, ∀ {S : Finset ℝ²} {A : Finset P} {L : Latin},
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → A.card ≤ d*S.card →
      Energy.Planar A k L → (∀ t ∈ L.T, Fourth S t) → C*L.cubes.card < S.card^5 := by
  obtain ⟨N,few⟩ := few_extended d k C cp
  refine ⟨N,?_⟩
  intro S A L n h a g q
  obtain ⟨D,l,fit⟩ := diagrams_of_cubes L
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ l)
    (few n h a g fit (fun _ ht => q _ (fit _ ht).near₀))

end
end OrchardRoots.Local

#print axioms OrchardRoots.Local.few_extended
#print axioms OrchardRoots.Local.few_extended_cubes
