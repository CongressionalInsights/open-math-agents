import Supply

/-!
# One global mask for all marks with a deficient supply
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S : Finset ℝ²} {T U D : Finset Line} {p : ℝ²} {L M : Line} {h : ℝ}
variable {v : Line → ℝ} {m k r R C B : ℕ}
variable {y x z : Line → ℝ²} {E : Finset (ℝ² × ℝ²)}

open MvPolynomial
variable {F : Model r} {w : Fin r → ℚ} {c d : Line → Bool} {a : Finset ℝ²}

variable {P : Finset ℝ²}

def deficient (S : Finset ℝ²) (T : Finset Line) (v : Line → ℝ) (m C B : ℕ)
    (F : Model r) (w : Fin r → ℚ) :=
  S.filter fun q => ¬Ready S T v m C B F w q

/-- One test chosen once per point. Every successful test for a deficient point
under this global mask belongs to a single small family of line IDs. -/
theorem mask (S : Finset ℝ²) (T : Finset Line) (v : Line → ℝ) (m C B : ℕ)
    (F : Model r) (w : Fin r → ℚ) :
    ∃ (E : Finset (ℝ² × ℝ²)) (lost : Finset Line) (bit : ℝ² → Bool),
      E.card ≤ B*S.card ∧ C*lost.card ≤ S.card^2 ∧
      ∀ {y x : Line → ℝ²}, Marked S T y → Marked S T x → (∀ l ∈ T, x l ≠ y l) →
        ∀ L ∈ T, x L ∈ deficient S T v m C B F w →
          Able T v m E y x (fun _ => bit (x L)) F w L → L ∈ lost := by
  let D := deficient S T v m C B F w
  have sub : D ⊆ S := filter_subset ..
  have chooseMask (q) (h : q ∈ D) :
      ∃ b A, A.card ≤ B ∧ C*(supply S T v m F w b q A).card < S.card := by
    have p := (mem_filter.mp h).2
    unfold Ready at p
    push Not at p
    exact p
  choose! bit A lim few using chooseMask
  let E := D.biUnion (fun q => (A q).image fun p => (q,p))
  let Ls (q) := supply S T v m F w (bit q) q (A q)
  refine ⟨E,D.biUnion Ls,bit,?_,?_,?_⟩
  · calc
      E.card ≤ ∑ q ∈ D, ((A q).image fun p => (q,p)).card := card_biUnion_le
      _ ≤ ∑ _ ∈ D, B := sum_le_sum fun q h => card_image_le.trans (lim q h)
      _ ≤ B*S.card := by
        rw [sum_const,smul_eq_mul,mul_comm]
        exact Nat.mul_le_mul_left _ (card_le_card sub)
  · calc
      _ ≤ C*(∑ q ∈ D, (Ls q).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _ ∈ D, S.card := by rw [mul_sum];exact sum_le_sum fun q h => (few q h).le
      _ ≤ S.card^2 := by
        rw [sum_const,smul_eq_mul,sq]
        exact Nat.mul_le_mul_right _ (card_le_card sub)
  intro y x py px ne L l h u
  refine mem_biUnion.mpr ⟨x L,h,supply_of_able py px ne l u ?_⟩
  exact fun _ i => mem_biUnion.mpr ⟨x L,h,mem_image_of_mem _ i⟩

def shortage (S : Finset ℝ²) (T : Finset Line) (v : Line → ℝ) (m C B : ℕ)
    (F : Model r) (w : Fin r → ℚ) :=
  let bad := deficient S T v m C B F w
  T.filter fun L => 1 < (bad.filter fun q => q ∈ L).card

theorem choose_trio (sub : ∀ l ∈ T, l ∈ four S) (ps : P ⊆ S) (dt : D ⊆ T)
    (many : ∀ l ∈ D, 1 < (P.filter fun q => q ∈ l).card) :
    ∃ y x z, Trio S T y x z ∧ ∀ l ∈ D, x l ∈ P ∧ z l ∈ P := by
  have get (l) (h : l ∈ T) :
      ∃ y x z : ℝ², (y ∈ S ∧ y ∈ l) ∧ (x ∈ S ∧ x ∈ l) ∧ (z ∈ S ∧ z ∈ l) ∧
        x ≠ y ∧ z ≠ y ∧ x ≠ z ∧ (l ∈ D → x ∈ P ∧ z ∈ P) := by
    let A := S.filter fun q => q ∈ l
    have size : A.card = 4 := four_points (sub _ h)
    have pair : ∃ x ∈ A, ∃ z ∈ A, x ≠ z ∧ (l ∈ D → x ∈ P ∧ z ∈ P) := by
      by_cases d : l ∈ D
      · obtain ⟨x,hx,z,hz,ne⟩ := one_lt_card.mp (many l d)
        obtain ⟨a,b⟩ := mem_filter.mp hx
        obtain ⟨c,e⟩ := mem_filter.mp hz
        exact ⟨x,mem_filter.mpr ⟨ps a,b⟩,z,mem_filter.mpr ⟨ps c,e⟩,ne,fun _ => ⟨a,c⟩⟩
      obtain ⟨x,hx,z,hz,ne⟩ := one_lt_card.mp (show 1 < A.card by omega)
      exact ⟨x,hx,z,hz,ne,fun b => (d b).elim⟩
    obtain ⟨x,hx,z,hz,ne,e⟩ := pair
    have extra : ¬ A ⊆ {x,z} := fun s => by
      have b := card_le_card s
      rw [size,card_pair ne] at b
      omega
    obtain ⟨y,hy,w⟩ := not_subset.mp extra
    simp only [mem_insert,mem_singleton,not_or] at w
    exact ⟨y,x,z,mem_filter.mp hy,mem_filter.mp hx,mem_filter.mp hz,Ne.symm w.1,Ne.symm w.2,ne,e⟩
  choose! y x z p a b m n f e using get
  exact ⟨y,x,z,⟨sub,p,a,b,m,n,f⟩,fun l h => e l (dt h) h⟩

end
end OrchardRoots.History

#print axioms OrchardRoots.History.mask
#print axioms OrchardRoots.History.choose_trio
