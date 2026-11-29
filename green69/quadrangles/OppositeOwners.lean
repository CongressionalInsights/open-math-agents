import OverlapPruning

/-! Pin an ordered pair of opposite completing marks and prune the resulting
row-column table in six slots at once. The determinant lemmas use the affine
chart with these two marks at infinity. -/
namespace OppositeOwners
open Finset
open scoped Classical

theorem pin_and_prune {E K V : Type*} (F : Finset E) (keys : Finset K)
    (marks : Finset V) (key : E → K) (valid : E → Prop) (slot : Fin 6 → E → V)
    (quota err : ℕ) (hne : keys.Nonempty) (typed : ∀ e ∈ F, key e ∈ keys)
    (exceptional : ∀ k ∈ keys, (F.filter fun e => key e = k ∧ ¬valid e).card ≤ err) :
    ∃ k ∈ keys, ∃ H ⊆ F.filter (fun e => key e = k ∧ valid e),
      F.card ≤ keys.card*(H.card + 6*marks.card*quota + err) ∧
      ∀ j v, v ∈ marks → (H.filter fun e => slot j e = v).Nonempty →
        quota ≤ (H.filter fun e => slot j e = v).card := by
  classical
  let bucket (k : K) := F.filter fun e => key e = k
  obtain ⟨k,hk,maximal⟩ := exists_max_image keys (fun l => (bucket l).card) hne
  have all : F ⊆ keys.biUnion bucket := by
    intro e he
    exact mem_biUnion.mpr ⟨key e, typed e he, mem_filter.mpr ⟨he,rfl⟩⟩
  have pin : F.card ≤ keys.card*(bucket k).card := by
    calc
      _ ≤ _ := card_le_card all
      _ ≤ ∑ l ∈ keys, (bucket l).card := card_biUnion_le
      _ ≤ ∑ _l ∈ keys, (bucket k).card := sum_le_sum maximal
      _ = _ := by simp
  let G := (bucket k).filter valid
  have eq : G = F.filter (fun e => key e = k ∧ valid e) := by
    ext e; simp [G,bucket,and_assoc]
  have removed : (bucket k).card ≤ G.card + err := by
    have parts := card_filter_add_card_filter_not (s := bucket k) valid
    have ex := exceptional k hk
    have same : ((bucket k).filter fun e => ¬valid e) =
        (F.filter fun e => key e = k ∧ ¬valid e) := by ext e; simp [bucket,and_assoc]
    rw [← same] at ex
    change G.card + _ = _ at parts
    omega
  let labels := (univ : Finset (Fin 6)) ×ˢ marks
  let hit (l : Fin 6 × V) (e : E) := slot l.1 e = l.2
  obtain ⟨H,sub,loss,good,_⟩ := QuadranglePruning.dense_shared_sides G labels
    (∅ : Finset Unit) hit (fun _ => ()) quota 0 (G.card+1) (by omega)
    (fun _ _ => (card_filter_le ..).trans (by omega))
  have budget : G.card ≤ H.card + 6*marks.card*quota := by simpa [labels] using loss
  exact ⟨k,hk,H,eq ▸ sub,pin.trans (Nat.mul_le_mul_left _ (by omega)),
    fun j v hv => good (j,v) (mem_product.mpr ⟨mem_univ _,hv⟩)⟩

/-- The line through the two ideal owners is the line at infinity.
The other two opposite connectors meet there precisely when their directions
are proportional. For nonzero directions this gives projective concurrence. -/
theorem common_ideal_direction (x y u v : ℝ) (left : x ≠ 0 ∨ y ≠ 0) :
    x*v-y*u = 0 ↔ ∃ t : ℝ, u=t*x ∧ v=t*y := by
  constructor
  · intro h
    by_cases hx : x = 0
    · have hy := left.resolve_left (not_not.mpr hx)
      refine ⟨v/y,?_,?_⟩
      · rw [hx,mul_zero]
        have hz : y*u=0 := by simpa [hx] using h
        exact (mul_eq_zero.mp hz).resolve_left hy
      · field_simp
    · refine ⟨u/x,?_,?_⟩
      · field_simp
      · field_simp
        nlinarith
  · rintro ⟨t,rfl,rfl⟩
    ring

/-- If the row and column segments cross and all four mixed marks are
interior to their segments, the two connector directions have opposite slopes. -/
theorem opposite_quadrants (x₀ y₀ x₁ y₁ u₀ v₀ u₁ v₁ : ℝ)
    (h₁ : x₀ < 0) (h₂ : y₀ < 0) (h₃ : 0 < x₁) (h₄ : 0 < y₁)
    (h₅ : u₀ < 0) (h₆ : 0 < v₀) (h₇ : 0 < u₁) (h₈ : v₁ < 0) :
    (x₁-x₀)*(v₁-v₀) - (y₁-y₀)*(u₁-u₀) < 0 := by
  exact sub_neg.mpr ((mul_neg_of_pos_of_neg (by linarith) (by linarith)).trans
    (mul_pos (by linarith) (by linarith)))

/-- The chord through two distinct points (x,x^3),(y,y^3) has
the parameter -x-y as its third intersection, counted with multiplicity. -/
theorem cusp_chord (x y z : ℝ) :
    (y-x)*(z^3-x^3) - (z-x)*(y^3-x^3) =
      (y-x)*(z-x)*(z-y)*(x+y+z) := by ring

/-- For cubics with the additive chord parameter, pinning the two opposite
completing marks pins the third intersection of all three connectors. -/
theorem cusp_common_parameter (a b c d v w : ℝ)
    (row : a+b+v=0) (column : c+d+w=0) :
    let o := -v-w
    v+w+o=0 ∧ (-a-c)+(-b-d)+o=0 ∧ (-a-d)+(-b-c)+o=0 := by
  dsimp
  constructor
  · ring
  constructor <;> linarith

end OppositeOwners
#print axioms OppositeOwners.pin_and_prune
#print axioms OppositeOwners.common_ideal_direction
#print axioms OppositeOwners.opposite_quadrants

#print axioms OppositeOwners.cusp_chord
#print axioms OppositeOwners.cusp_common_parameter
