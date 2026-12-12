import AngularEnds
import PencilColors

/-!
# A cover by bounded-depth angular intervals with reusable source dictionaries
-/

namespace OrchardRoots.Cuts
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Partition Trio Marked Key zone past)

variable {S B W : Finset ℝ²} {T U V A : Finset Line} {C m R K : ℕ}
  {x y z : Line → ℝ²} {v : Line → ℝ} {h : ℝ} {l k : Line}

open Recover (Works length)
open Freeze (From contains degree touches)
open Shift (Tests)
open History (Ordered)
variable {r s b : ℕ} {D : Tests (Fin r)}

open Window (Uniform near Listed few_listed Reads)
variable {M H : ℕ} {E : ℝ² → Finset ℝ²}

variable {ι : Type*} {I : Finset ι} {P : ι → ℝ²} {L R' : ι → ℝ} {f : Line → ι}

structure Cover (A : Finset Line) (v : Line → ℝ) (x y : Line → ℝ²)
    (I : Finset ι) (P : ι → ℝ²) (L R' : ι → ℝ) (f : Line → ι)
    (E : ℝ² → Finset ℝ²) (H : ℕ) : Prop where
  valid : ∀ i ∈ I, L i ≤ R' i
  depth : ∀ i ∈ I, (overlap I P L R' i).card ≤ H
  target : ∀ l ∈ A, f l ∈ I
  site : ∀ l ∈ A, y l = P (f l)
  lower : ∀ l ∈ A, L (f l) ≤ v l
  upper : ∀ l ∈ A, v l ≤ R' (f l)
  fits : ∀ l ∈ A, ∀ j ∈ A, f j = f l → x j ∈ E (x l)

lemma Cover.count (g : Cover A v x y I P L R' f E H)
    (u : Uniform D C b s) (bs : b ≤ s)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (p : Trio S T y x z)
    (o : Ordered S T h v) (lo : s ≤ m) (hi : m ≤ S.card) (a : A ⊆ T)
    (bound : ∀ q ∈ S, (E q).card ≤ M) :
    C*A.card ≤ H*(S.card^2 + C*(((2*M)^r * (Freeze.degree D)^2) * S.card)) +
      C*(I.card*(2*m)) := by
  obtain ⟨c,small,sep⟩ := pencil_colors g.valid g.depth
  let ends (i : ι) := margin T v y (P i) (L i) (R' i) m
  let F := I.biUnion ends
  let G := A \ F
  have rare : F.card ≤ I.card*(2*m) :=
    card_biUnion_le.trans ((sum_le_sum (fun i _ =>
      margin_bound p o (P i) (L i) (R' i) m)).trans_eq (by rw [sum_const,smul_eq_mul]))
  have inside : G ⊆ A := sdiff_subset
  have maps : Set.MapsTo (c ∘ f) (↑G) (↑(range H)) :=
    fun j e => mem_range.mpr (small _ (g.target _ (inside e)))
  have one (i) (_ : i ∈ range H) :
      C*(G.filter fun l => (c ∘ f) l = i).card ≤ S.card^2 +
        C*(((2*M)^r * (Freeze.degree D)^2) * S.card) := by
    refine (within_count u cap p o lo hi bs ((filter_subset ..).trans
      (inside.trans a)) bound ?_).le
    intro l el j ej n
    obtain ⟨d,k⟩ := mem_filter.mp el
    obtain ⟨e,w⟩ := mem_filter.mp ej
    have al := inside d
    have aj := inside e
    apply g.fits _ al _ aj
    apply sep _ (g.target _ al) _ (g.target _ aj) _ (w.trans k.symm)
    have no : l ∉ ends (f l) := fun bad => (mem_sdiff.mp d).2
      (mem_biUnion.mpr ⟨_,g.target _ al,bad⟩)
    obtain ⟨h₁,h₂⟩ := margin_interior (a al) (g.site _ al) (g.lower _ al) (g.upper _ al) no n
    exact ⟨(g.site _ aj).symm.trans ((mem_filter.mp n).2.1.trans (g.site _ al)),
      (g.lower _ aj).trans h₂,h₁.trans (g.upper _ aj)⟩
  have total := sum_le_sum one
  rw [←mul_sum,←card_eq_sum_card_fiberwise maps,sum_const,smul_eq_mul,card_range] at total
  have sub : A ⊆ G ∪ F := by
    intro l e
    exact mem_union.mpr (or_iff_not_imp_right.mpr (fun ne => mem_sdiff.mpr ⟨e,ne⟩))
  refine (Nat.mul_le_mul_left C ((card_le_card sub).trans (card_union_le ..))).trans ?_
  rw [mul_add]
  exact Nat.add_le_add total (Nat.mul_le_mul_left C rare)

end
end OrchardRoots.Cuts

#print axioms OrchardRoots.Cuts.Cover.count
