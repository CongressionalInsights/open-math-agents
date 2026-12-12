import JoinPairs

/-!
# Shared endpoints and joins too close to either source line
-/

namespace OrchardRoots.Spacing
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Trio Ordered Marked)
open Zone (Good relative budget)
open Broad (seen Shallow)
open Freeze (touches)
open Belt (dist triangle)
open scoped symmDiff

variable {S A B Q X Y : Finset ℝ²} {T U V W : Finset Line}
  {x y z : Line → ℝ²} {p q a : ℝ²} {l j k : Line} {h : ℝ} {v : Line → ℝ}
  {m n d H L M K C R : ℕ} {E : ℝ² → Finset ℝ²} {s t : ℝ}
variable {P G F : Finset (Line × Line)} {w : Line × Line} {J : ℕ}

open Broad (along along_paint)
open Zone (Wires)
open Belt (paint region spot)
variable {b c u₀ : ℝ²}
open Roof (Ray read Sep under Over)
variable {a₀ : Ray} {O R Z : Finset Ray} {N : ℕ}
variable {D b I : ℕ}
variable {p' q' a' b' : ℝ²} {σ τ ι : ℝ} {r t₀ : ℕ}
  {e e' : ℝ² × ℝ²} {I₀ : Finset (ℝ² × ℝ²)}
open Zone (relative_value)

open OrchardRoots.Flow (neighbors view partners sight code Mix pool)


lemma appears (u : Good S h) (o : Ordered S T h v) (mark : Marked S T y)
    (sub : ∀ l ∈ T, l ∈ four S) (i : k ∈ T)
    (e : Belt.dist (code S h v y k) (seen h S p t) ≤ r) :
    k ∈ umbrella S h p r := by
  obtain ⟨a,ea,ak,ne⟩ := History.partner (sub _ i) (mark _ i).2
  have z : join S h (y k) a = code S h v y k :=
    tie_code u (mark _ i).1 ea ne (o k i _ (mark _ i).1 (mark _ i).2 a ea ak)
  have b : (y k,a) ∈ outer S h p r := mem_filter.mpr ⟨mem_product.mpr ⟨(mark _ i).1,ea⟩,
    ne,t,z.symm ▸ e⟩
  exact mem_union_left _ (mem_image.mpr ⟨(y k,a),b,line_through (sub _ i) (mark _ i).2 ak ne⟩)

def pressure (S : Finset ℝ²) (T : Finset Line) (h : ℝ) (v : Line → ℝ)
    (y : Line → ℝ²) (d r : ℕ) :=
  S.biUnion fun p => (umbrella S h p r).biUnion fun k =>
    (T.filter fun l => p ∈ l ∧ Belt.dist (code S h v y l) (code S h v y k) ≤ d).image
      fun l => (l,k)

lemma counted (near : (l,k) ∈ neighbors S T h v y d)
    (ep : p ∈ S) (pl : p ∈ l) (z : k ∈ umbrella S h p r) :
    (l,k) ∈ pressure S T h v y d r := by
  obtain ⟨g,b⟩ := mem_filter.mp near
  exact mem_biUnion.mpr ⟨p,ep,mem_biUnion.mpr ⟨k,z,mem_image.mpr
    ⟨l,mem_filter.mpr ⟨(mem_product.mp g).1,pl,b⟩,rfl⟩⟩⟩

lemma pressure_size (u : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (o : Ordered S T h v) (mark : Marked S T y) (sub : ∀ l ∈ T, l ∈ four S)
    (d r : ℕ) :
    (pressure S T h v y d r).card ≤ 20020*S.card^2*(r+1)*(d+1) := by
  refine (card_biUnion_le_card_mul _ _ (10010*S.card*(r+1)*(2*d+2)) ?_).trans_eq (by ring)
  intro p ep
  refine (card_biUnion_le_card_mul _ _ (2*d+2) ?_).trans
    (Nat.mul_le_mul_right _ (umbrella_size u cap ep r))
  intro k _
  exact card_image_le.trans (Flow.inner_marks (X := code S h v y k)
    u o mark sub (filter_subset ..) ep (fun _ e => (mem_filter.mp e).2.1)
      (fun _ e => (mem_filter.mp e).2.2))

def alerts (S : Finset ℝ²) (T : Finset Line) (h : ℝ) (v : Line → ℝ)
    (y : Line → ℝ²) (d r : ℕ) :=
  let P := pressure S T h v y d r
  rectangles S h r ∪ (P ∪ P.image Prod.swap)

theorem alerts_size (u : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (o : Ordered S T h v) (mark : Marked S T y) (sub : ∀ l ∈ T, l ∈ four S)
    (le : r ≤ d) : (alerts S T h v y d r).card ≤ 140040*S.card^2*(r+1)*(d+1) := by
  have a := pressure_size u cap o mark sub d r
  have b : (rectangles S h r).card ≤ 100000*S.card^2*(r+1)*(d+1) := by
    refine (rectangles_size u cap _).trans ?_
    rw [sq (r+1),←mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  exact (card_union_le ..).trans ((Nat.add_le_add b ((card_union_le ..).trans
    (Nat.add_le_add a (card_image_le.trans a)))).trans_eq (by ring))

end
end OrchardRoots.Spacing

#print axioms OrchardRoots.Spacing.appears
#print axioms OrchardRoots.Spacing.counted
#print axioms OrchardRoots.Spacing.pressure_size
#print axioms OrchardRoots.Spacing.alerts_size
