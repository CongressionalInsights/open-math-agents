import Roots
import Tripartite
import Moments

/-! The joint target and the two branches of Green's R5 reduction. -/
namespace OrchardRoots
open Finset Green69 OMA.R_Green69_green_69_R5
open scoped Classical

private theorem from_table {A B C D : Finset (ℝ × ℝ)}
    {T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))}
    (ba : B ⊆ A) (ca : C ⊆ A) (da : D ⊆ A)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D)
    (sub : T ⊆ B ×ˢ (C ×ˢ D))
    (col : ∀ t ∈ T, t.2.2 ∈ line[ℝ, t.1, t.2.1])
    (uniq : ∀ a b c₁ c₂, (a,b,c₁) ∈ T → (a,b,c₂) ∈ T → c₁ = c₂) :
    T.card ≤ numPairsWithThird A := by
  change T.card ≤ (rich A).card
  apply card_le_card_of_injOn (fun t => (t.1,t.2.1))
  · rintro ⟨x,y,z⟩ h
    have ⟨hx, hy, hz⟩ := (show x ∈ B ∧ y ∈ C ∧ z ∈ D by
      simpa using sub h)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ba hx, ca hy⟩,
      (show x ≠ y from fun e => disjoint_left.mp bc hx (e.symm ▸ hy)), z, da hz,
      (show z ≠ x from fun e => disjoint_left.mp bd hx (e ▸ hz)),
      (show z ≠ y from fun e => disjoint_left.mp cd hy (e ▸ hz)), col _ h⟩
  · rintro ⟨x,y,z⟩ h ⟨x',y',z'⟩ h' e
    change (x,y) = (x',y') at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rw [uniq x y z z' h h']

theorem high_of_green (h : type_of% @Green69.green_69) : H3 := by
  intro k _ γ c₃ c₄ η hg _ _ _
  obtain ⟨c,hc,g⟩ := h k γ hg
  refine ⟨c,hc,0,?_⟩
  intro A B C D T _ cap ba ca da bc bd cd sub many col uniq _ _
  dsimp only
  intro _ _ _ _
  exact g A cap (many.trans (Nat.cast_le.mpr (from_table ba ca da bc bd cd sub col uniq)))

theorem low_of_green (h : type_of% @Green69.green_69) : H4 := by
  intro k _ γ c₃ c₄ hg _ _
  obtain ⟨c,hc,g⟩ := h k γ hg
  refine ⟨1,one_pos,c,hc,0,?_⟩
  intro A B C D T _ cap ba ca da bc bd cd sub many col uniq _ _
  dsimp only
  intro _ _ _ _ _
  exact g A cap (many.trans (Nat.cast_le.mpr (from_table ba ca da bc bd cd sub col uniq)))

theorem exact_split : (type_of% @Green69.green_69) ↔ H3 ∧ H4 :=
  ⟨fun h => ⟨high_of_green h, low_of_green h⟩, fun hs =>
    OMA.R_Green69_green_69_R5.main OMA.TripartiteSolution OMA.MomentsSolution hs.1 hs.2⟩

/-- Both research statements are conclusions. The two incidence inputs remain explicit. -/
theorem joint (high : H3) : H4 ↔
    (type_of% @Green69.green_69) ∧ (type_of% @Erdos101.erdos_101) := by
  constructor
  · intro low
    have g := exact_split.mpr ⟨high,low⟩
    exact ⟨g, green_implies_erdos g⟩
  · exact fun h => low_of_green h.1

#print axioms exact_split
#print axioms joint
end OrchardRoots
