import JoinSight

/-!
# When two different cross joins are close at disjoint endpoints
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


def bridges (S : Finset ℝ²) (h : ℝ) (p : ℝ²) (r : ℕ) :=
  (outer S h p r).biUnion fun z =>
    (rays S h p (join S h z.1 z.2) r).image fun q => (line[ℝ,p,z.1],line[ℝ,q,z.2])

def rectangles (S : Finset ℝ²) (h : ℝ) (r : ℕ) :=
  S.biUnion fun p => bridges S h p r

lemma rectangles_size (u : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (r : ℕ) : (rectangles S h r).card ≤ 100000*S.card^2*(r+1)^2 := by
  have b (p) (e : p ∈ S) : (bridges S h p r).card ≤ 10000*S.card*(r+1)*(10*(r+1)) := by
    refine le_trans (card_biUnion_le_card_mul _ _ (10*(r+1)) ?_)
      (Nat.mul_le_mul_right _ (outer_size u cap _ _))
    intro z _
    exact card_image_le.trans ((rays_size u cap e _ _).trans (by omega))
  exact (card_biUnion_le_card_mul _ _ _ b).trans_eq (by ring)

lemma opposite (hl : l ∈ four S) (hk : k ∈ four S)
    (ep : p ∈ S) (pl : p ∈ l) (eq : q ∈ S) (qk : q ∈ k)
    (ep' : p' ∈ S) (pl' : p' ∈ l) (eq' : q' ∈ S) (qk' : q' ∈ k)
    (ne : p ≠ q) (ne' : p' ≠ q') (a : p ≠ p') (b : q ≠ q')
    (small : Belt.dist (join S h p q) (join S h p' q') ≤ r) :
    (l,k) ∈ rectangles S h r := by
  have o : (p',q') ∈ outer S h p r := mem_filter.mpr
    ⟨mem_product.mpr ⟨ep',eq'⟩,ne',time h p q,(Belt.flip ..).le.trans small⟩
  have i : q ∈ rays S h p (join S h p' q') r := mem_filter.mpr ⟨eq,ne,small⟩
  refine mem_biUnion.mpr ⟨p,ep,mem_biUnion.mpr ⟨(p',q'),o,mem_image.mpr ⟨q,i,?_⟩⟩⟩
  exact Prod.ext (line_through hl pl pl' a) (line_through hk qk qk' b)

def umbrella (S : Finset ℝ²) (h : ℝ) (p : ℝ²) (r : ℕ) :=
  ((outer S h p r).image fun z => line[ℝ,z.1,z.2]) ∪ S.biUnion fun q =>
    (rays S h p (join S h p q) r).image fun q' => line[ℝ,q,q']

lemma umbrella_size (u : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (ep : p ∈ S) (r : ℕ) : (umbrella S h p r).card ≤ 10010*S.card*(r+1) := by
  refine (card_union_le ..).trans ((Nat.add_le_add
    (card_image_le.trans (outer_size u cap _ _)) (card_biUnion_le_card_mul _ _ (10*(r+1)) ?_)).trans_eq
      (by ring))
  intro q _
  exact card_image_le.trans ((rays_size u cap ep _ _).trans (by omega))

lemma repeated (hk : k ∈ four S) (eq : q ∈ S) (qk : q ∈ k)
    (eq' : q' ∈ S) (qk' : q' ∈ k) (n : q ≠ q') (d : p ≠ q')
    (small : Belt.dist (join S h p q) (join S h p q') ≤ r) :
    k ∈ umbrella S h p r :=
  mem_union_right _ (mem_biUnion.mpr ⟨q,eq,mem_image.mpr ⟨q',mem_filter.mpr
    ⟨eq',d,(Belt.flip ..).le.trans small⟩,line_through hk qk qk' n⟩⟩)

end
end OrchardRoots.Spacing

#print axioms OrchardRoots.Spacing.rectangles_size
#print axioms OrchardRoots.Spacing.opposite
#print axioms OrchardRoots.Spacing.umbrella_size
#print axioms OrchardRoots.Spacing.repeated
