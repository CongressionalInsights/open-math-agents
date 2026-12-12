import JoinCodes

/-!
# All ordered pairs defining a join near an arbitrary reference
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


def outer (S : Finset ℝ²) (h : ℝ) (p : ℝ²) (r : ℕ) :=
  (S ×ˢ S).filter fun z => z.1 ≠ z.2 ∧ ∃ t,
    Belt.dist (join S h z.1 z.2) (seen h S p t) ≤ r

lemma outer_size (u : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (p : ℝ²) (r : ℕ) : (outer S h p r).card ≤ 10000*S.card*(r+1) := by
  let f := relative h 1 p
  obtain ⟨P,n,k⟩ := Belt.near_corners (Zone.relative_inj u one_ne_zero p)
    (Zone.relative_cap cap one_ne_zero p h) r
  have sub : outer S h p r ⊆ P ∪ P.image Prod.swap := by
    rintro ⟨a,b⟩ e
    obtain ⟨i,ne,t,z⟩ := mem_filter.mp e
    obtain ⟨ea,eb⟩ := mem_product.mp i
    have w : f.value a (time h a b) = f.value b (time h a b) := by
      rw [show f = relative h 1 p from rfl,relative_value,relative_value,tie u ea eb ne]
    have g : Belt.region f S (time h a b) (f.value a (time h a b)) = join S h a b :=
      Broad.same_sign h p S _ _
    have act : f.act S t = seen h S p t := by
      ext q
      simp only [f,Zone.Wires.act,mem_filter,seen,relative_value,one_mul,sub_pos]
    have y := k a ea b eb ne _ t w (by
      change Belt.dist (Belt.region f S _ (f.value _ _)) (f.act S t) ≤ _
      rw [g,act]
      exact z.trans (by omega))
    exact y.elim (mem_union_left _) (fun z => mem_union_right _
      (mem_image.mpr ⟨(b,a),z,rfl⟩))
  exact (card_le_card sub).trans ((card_union_le ..).trans
    ((Nat.add_le_add n (card_image_le.trans n)).trans_eq (by ring)))

def rays (S : Finset ℝ²) (h : ℝ) (p : ℝ²) (X : Finset ℝ²) (r : ℕ) :=
  S.filter fun q => p ≠ q ∧ Belt.dist (join S h p q) X ≤ r

lemma rays_size (u : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (ep : p ∈ S) (X : Finset ℝ²) (r : ℕ) :
    (rays S h p X r).card ≤ 2*r+8 :=
  near_at u cap ep (filter_subset ..) (fun _ i => (mem_filter.mp i).2.1)
    (fun _ i => (mem_filter.mp i).2.2)

end
end OrchardRoots.Spacing

#print axioms OrchardRoots.Spacing.outer_size
#print axioms OrchardRoots.Spacing.rays_size
