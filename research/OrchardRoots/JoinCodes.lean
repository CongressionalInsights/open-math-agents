import TransverseRows

/-!
# The exact sign code of the join through two distinct marks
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


def time (h : ℝ) (p q : ℝ²) := (relative h 1 0).meet p q

def join (S : Finset ℝ²) (h : ℝ) (p q : ℝ²) := seen h S p (time h p q)

lemma tie (u : Good S h) (ep : p ∈ S) (eq : q ∈ S) (ne : p ≠ q) :
    val h (time h p q) (chart p) = val h (time h p q) (chart q) := by
  have k := Zone.relative_inj u one_ne_zero (0 : ℝ²)
  have w := Zone.Wires.meet_value (f := relative h 1 0) (p := p) (q := q)
    (fun e => ne (k ep eq e))
  simp only [relative_value,one_mul,sub_left_inj] at w
  exact w

lemma tie_code (u : Good S h) (ep : p ∈ S) (eq : q ∈ S) (ne : p ≠ q)
    (b : val h t (chart p) = val h t (chart q)) :
    join S h p q = seen h S p t := by
  rw [join,Zone.unique_time u ep eq ne (tie u ep eq ne) b]

lemma reverse (u : Good S h) (ep : p ∈ S) (eq : q ∈ S) (ne : p ≠ q) :
    join S h p q = join S h q p := by
  rw [tie_code u eq ep ne.symm (tie u ep eq ne).symm]
  unfold join seen
  rw [tie u ep eq ne]

/-- Count all endpoints at one fixed pivot, including joins which support no rich event. -/
lemma near_at (u : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (ep : p ∈ S) (qs : Q ⊆ S) (diff : ∀ q ∈ Q, p ≠ q)
    (near : ∀ q ∈ Q, Belt.dist (join S h p q) X ≤ d) : Q.card ≤ 2*d+8 := by
  rcases Q.eq_empty_or_nonempty with z|e
  · simp [z]
  obtain ⟨a,i,lo⟩ := exists_min_image Q (time h p) e
  obtain ⟨b,j,hi⟩ := exists_max_image Q (time h p) e
  let W := join S h p a ∆ join S h p b
  have sz : W.card ≤ 2*d := by
    have w := (Belt.triangle (join S h p a) X (join S h p b)).trans
      (Nat.add_le_add (near a i) ((Belt.flip ..).le.trans (near b j)))
    rw [←two_mul] at w
    unfold Belt.dist at w
    rw [show (fun a b : ℝ² => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq ℝ²) from Subsingleton.elim ..] at w
    exact w
  let A := fun t => S.filter fun q => val h t (chart q) = val h t (chart p)
  have small (t) : (A t).card ≤ 4 := Flow.ray_cap cap h t (val h t (chart p))
  have sub : Q ⊆ W ∪ (A (time h p a) ∪ A (time h p b)) := by
    intro q e
    have b := tie u ep (qs e) (diff q e)
    rcases (lo _ e).eq_or_lt with z|z
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨qs e,by rw [z,b]⟩))
    rcases (hi _ e).eq_or_lt with g|g
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨qs e,by rw [←g,b]⟩))
    exact mem_union_left _ (Broad.strict_cross u ep (qs e) (diff q e).symm b z g (qs e))
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add sz ((card_union_le ..).trans (Nat.add_le_add (small _) (small _)))))

end
end OrchardRoots.Spacing

#print axioms OrchardRoots.Spacing.tie
#print axioms OrchardRoots.Spacing.reverse
#print axioms OrchardRoots.Spacing.near_at
