import AllObservations

/-!
# All but a prescribed number of partners at almost every center
-/

namespace OrchardRoots.Glass
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Zone (Good Wires relative relative_value)
open Broad (seen along along_paint)
open Belt (dist triangle paint spot)
open OrchardRoots.Flow (visible)
open Spacing (join time tie)
open scoped symmDiff

variable {S A B X Y W : Finset ℝ²} {p q a c : ℝ²}
  {h b s t u v w z r : ℝ} {d n m H L R J M K C N : ℕ}
  {P Q : Finset (ℝ² × ℝ²)} {I : Finset ℝ}
open OrchardRoots.Flow (neighbors code sight pool view affected)
open History (Marked Ordered)
variable {T U : Finset Line} {l k : Line} {y : Line → ℝ²} {v₀ : Line → ℝ}
  {E : ℝ² → Finset ℝ²} {i : Line × Line} {r₀ : ℕ}

def satisfies (S : Finset ℝ²) (h : ℝ) (v₀ : Line → ℝ) (y : Line → ℝ²)
    (d r H L : ℕ) (l k : Line) :=
  Cross S h d H L l k ∧ Flow.Mix S h v₀ y (L*d) l k ∧ Spacing.Spread S h v₀ y l k r

def unfit (S : Finset ℝ²) (T : Finset Line) (h : ℝ) (v₀ : Line → ℝ) (y : Line → ℝ²)
    (d r H L : ℕ) (l : Line) :=
  (view S T h v₀ y d l).filter fun k => ¬ satisfies S h v₀ y d r H L l k

lemma near_mixed (g : Good S h) (o : Ordered S T h v₀) (mark : Marked S T y)
    (el : l ∈ T) (j : k ∈ view S T h v₀ y d l)
    (a : compact S h d H (code S h v₀ y l)) (b : Cross S h d H L l k) :
    Flow.Mix S h v₀ y (L*d) l k := by
  intro p ep pl q eq qk
  obtain ⟨n,c⟩ := b _ ep pl _ eq qk
  have x : p ∈ visible S h (code S h v₀ y l) d := by
    refine mem_filter.mpr ⟨ep,v₀ l,?_⟩
    rw [← Flow.change_mark o mark el ep pl,distance]
    simp
  have w := c _ (filter_subset ..) a x ((Flow.localized o mark j).2.2 _ eq qk)
  exact ⟨n,time h p q,tie g ep eq n,w⟩

lemma cover_unfit (g : Good S h) (o : Ordered S T h v₀) (mark : Marked S T y)
    (sub : ∀ l ∈ T, l ∈ four S) (el : l ∈ T)
    (a : compact S h d H (code S h v₀ y l)) :
    unfit S T h v₀ y d r₀ H L l ⊆
      (T.filter fun k => (l,k) ∈ failed S T h v₀ y d d H L) ∪
      (T.filter fun k => (l,k) ∈ Spacing.alerts S T h v₀ y d r₀) := by
  intro k i
  obtain ⟨j,z⟩ := mem_filter.mp i
  obtain ⟨ek,w⟩ := mem_filter.mp j
  have m : (l,k) ∈ neighbors S T h v₀ y d :=
    mem_filter.mpr ⟨mem_product.mpr ⟨el,ek⟩,w⟩
  by_cases b : Cross S h d H L l k
  · refine mem_union_right _ (mem_filter.mpr ⟨ek,?_⟩)
    by_contra no
    exact z ⟨b,near_mixed g o mark el j a b,Spacing.spread g o mark sub m
      (fun p ep pl q eq qk => (b p ep pl q eq qk).1) no⟩
  exact mem_union_left _ (mem_filter.mpr ⟨ek,mem_filter.mpr ⟨m,b⟩⟩)

lemma unfit_bound (g : Good S h) (o : Ordered S T h v₀) (mark : Marked S T y)
    (sub : ∀ l ∈ T, l ∈ four S) (el : l ∈ T)
    (a : compact S h d H (code S h v₀ y l))
    (b : l ∉ Spacing.losses T (failed S T h v₀ y d d H L) (2*K) d)
    (c : l ∉ Spacing.losses T (Spacing.alerts S T h v₀ y d r₀) (2*K) d) :
    K*(unfit S T h v₀ y d r₀ H L l).card < d^2 := by
  have e := Nat.mul_le_mul_left K ((card_le_card
    (cover_unfit (L := L) (r₀ := r₀) g o mark sub el a)).trans (card_union_le ..))
  simp only [Spacing.losses,mem_filter,el,true_and,not_le,mul_assoc 2] at b c
  rw [mul_add] at e
  omega

end
end OrchardRoots.Glass

#print axioms OrchardRoots.Glass.near_mixed
#print axioms OrchardRoots.Glass.cover_unfit
#print axioms OrchardRoots.Glass.unfit_bound
