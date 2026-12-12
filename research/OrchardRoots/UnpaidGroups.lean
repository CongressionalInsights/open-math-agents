import GroupCatalog
import TicketCount

/-!
# A group with many uncharged pairs would recover the pivot
-/

namespace OrchardRoots.Broad
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Track (Busy supports star dense_restriction)
open Freeze (touches)
open Shift (Tests)
open Recover (Works length)
open Gap (step cost)

variable {S B Y Z W A : Finset ℝ²} {T U V N : Finset Line}
  {l k : Line} {p q : ℝ²} {m n i L R C H : ℕ}
variable {t r : ℕ} {D : Tests (Fin (length L))}

open History (Partition Ordered Trio Marked zone position position_inj)
open Window (inZone sample size_sample zoneRate)
open Gap (Earlier index)
variable {X G : Finset ℝ²} {A₀ V₀ : Finset Line}
   {x y z : Line → ℝ²} {h : ℝ} {v : Line → ℝ} {g K : ℕ}
   {P : Partition S T v m y} {c : Box}

open Zone (Good relative relative_value allInputs Prior budget Wires)
variable {d M : ℕ} {F : Tests (Fin r)} {a : ℝ²} {ρ s : ℝ} {E : ℝ² → Finset ℝ²}

open Grouping (Close nearby unique)
variable {j i₀ : Line} {f : ℕ}

open scoped symmDiff
variable {b e N₀ : ℕ} {I : ℝ² → Finset (Finset ℝ²)} {τ σ : ℝ}


def Unpaid (S : Finset ℝ²) (E : ℝ² → Finset ℝ²) (T : Finset Line)
    (v : Line → ℝ) (y : Line → ℝ²) (g : ℕ) (W : Finset (Line × Line)) (l j : Line) : Prop :=
  Conflict S E T v y g l j ∧ (l,j) ∉ W

def scraps (F : Tests (Fin r)) (R : ℕ) (B : Finset ℝ²) (p : ℝ²) (P : Finset ℝ²) :=
  if p ∈ run F R P then ∅ else P ∩ B

lemma scraps_bound (reveal : ∀ Y ⊆ B, b ≤ H*Y.card → p ∈ run F R Y) (P : Finset ℝ²) :
    H*(scraps F R B p P).card ≤ b := by
  unfold scraps
  split
  · simp
  next e =>
    by_contra! w
    exact e (run_mono F R inter_subset_left (reveal _ inter_subset_right w.le))

lemma to_scraps (tr : Trio S T y x z) (el : l ∈ T) (ej : j ∈ T) (ea : a ∈ ally S y l)
    (w : Earlier T v y g 1 l j) (n : (l,j) ∉ tickets F R I S) (b : q ∈ B)
    (c : q ∈ j) (ne : q ≠ y l) (ep : X ∈ I a) (inP : q ∈ X) :
    q ∈ scraps F R B (y l) X := by
  obtain ⟨na,i⟩ := mem_erase.mp ea
  obtain ⟨aa,al⟩ := mem_filter.mp i
  unfold scraps
  split
  next e =>
    exfalso
    apply n
    refine mem_biUnion.mpr ⟨a,aa,mem_biUnion.mpr ⟨X,ep,mem_image.mpr
      ⟨(y l,q),mem_product.mpr ⟨e,inP⟩,?_⟩⟩⟩
    exact Prod.ext (line_through (tr.sub _ el) al (tr.pivot _ el).2 na)
      (line_through (tr.sub _ ej) c (w.1 ▸ (tr.pivot _ ej).2) ne)
  exact mem_inter.mpr ⟨inP,b⟩

lemma group_unpaid (cap : NonCollinearFor 5 (S : Set ℝ²))
    (u : Good S h) (tr : Trio S T y x z) (o : Ordered S T h v)
    (at' : Atlas S h E (C*m+4) (C*(m+g)+4) I) (vt : V ⊆ T)
    (el : l ∈ T) (es : ∀ a ∈ S, E a ⊆ S) (en : Encloses T V v y m k τ)
    (kl : Light S T h v y C m k) (ll : Light S T h v y C (m+g) l)
    (hs : supports S B V) (reveal : ∀ Y ⊆ B, b ≤ H*Y.card → y l ∈ run F R Y) :
    H*(V.filter (Unpaid S E T v y g (tickets F R I S) l)).card ≤ 8*b := by
  let G := Unpaid S E T v y g (tickets F R I S) l
  rcases (V.filter G).eq_empty_or_nonempty with e|e
  · change H*(V.filter G).card ≤ _
    simp [e]
  obtain ⟨j,ej⟩ := e
  obtain ⟨i,c,_⟩ := mem_filter.mp ej
  have w (a) (ea : a ∈ ally S y l) :=
    group_catalog cap u tr o at' vt el ea (es _ (mem_filter.mp (mem_erase.mp ea).2).1)
      en i c.1 kl ll
  choose! P ep Q eq sub using w
  let L := fun a => scraps F R B (y l) (P a) ∪ scraps F R B (y l) (Q a)
  have one (a) (_ : a ∈ ally S y l) : H*(L a).card ≤ 2*b := by
    refine (Nat.mul_le_mul_left H (card_union_le ..)).trans ?_
    rw [mul_add,two_mul]
    exact Nat.add_le_add (scraps_bound reveal _) (scraps_bound reveal _)
  have count : H*((ally S y l).biUnion L).card ≤ 8*b := by
    have n : (ally S y l).card ≤ 4 := (card_erase_le ..).trans_eq (four_points (tr.sub _ el))
    refine (Nat.mul_le_mul_left H card_biUnion_le).trans ?_
    rw [mul_sum]
    refine (sum_le_sum one).trans ?_
    rw [sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ n).trans_eq (by ring)
  have incl : V.filter G ⊆ ((ally S y l).biUnion L).image fun q => line[ℝ,y l,q] := by
    intro j e
    obtain ⟨i,⟨d,a,aa,al,na,q,qa,b,c,ne⟩,n⟩ := mem_filter.mp e
    have ea : a ∈ ally S y l := mem_erase.mpr ⟨na,mem_filter.mpr ⟨aa,al⟩⟩
    refine mem_image.mpr ⟨q,mem_biUnion.mpr ⟨a,ea,?_⟩,
      line_through (tr.sub _ (vt i)) (d.1 ▸ (tr.pivot _ (vt i)).2) c ne.symm⟩
    have applyP {X : Finset ℝ²} := to_scraps (X := X) (B := B) tr el (vt i) ea d n ((hs _ i).2 _ b c) c ne
    rcases mem_union.mp (sub a ea j i q qa c ne) with r|r
    · exact mem_union_left _ (applyP (ep a ea) r)
    exact mem_union_right _ (applyP (eq a ea) r)
  exact (Nat.mul_le_mul_left H ((card_le_card incl).trans card_image_le)).trans count

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.scraps_bound
#print axioms OrchardRoots.Broad.to_scraps
#print axioms OrchardRoots.Broad.group_unpaid
