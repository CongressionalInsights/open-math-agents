import GapCount

/-!
# Uniform recovery of the opposite mark from strictly earlier lines, beyond a blank interval
-/

namespace OrchardRoots.Gap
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

open Window (Listed Uniform Reads Rectangle near rate)
open History (position position_mono position_inj position_lt)
variable {g d i f : ℕ} {F : Tests (Fin i)} {H Y Z : Finset ℝ²} {q : ℝ²}

variable {P : Partition S T v m y}
open Window (single_class class_near)

def Valid (D : Tests (Fin r)) (F : Tests (Fin i)) (C b s f : ℕ) : Prop :=
  ∀ {S : Finset ℝ²} {T : Finset Line} {x y z : Line → ℝ²} {h : ℝ}
    {v : Line → ℝ} {g : ℕ}, NonCollinearFor 5 (S : Set ℝ²) →
    Trio S T y x z → Ordered S T h v → s ≤ g → f*g ≤ S.card →
    ∀ A ⊆ T, C*(A.filter fun l => ¬ Direct D F T A v y x z (f*g) g b l).card < S.card^2

theorem valid (C : ℕ) (cp : 0 < C) :
    ∃ b s f : ℕ, 0 < b ∧ b ≤ s ∧ 0 < f ∧
      ∃ r i : ℕ, ∃ D : Tests (Fin r), ∃ F : Tests (Fin i), Valid D F C b s f := by
  obtain ⟨b,s,bp,bs,r,D,u⟩ := Window.uniform (3*C) (by positivity)
  obtain ⟨d,f,_,fp,i,F,m⟩ := mixed (3*C) (by positivity)
  exact ⟨b,max s d,f,bp,bs.trans (le_max_left ..),fp,r,i,D,F,
    fun cap p o lo hi _ a => direct_count u m bp fp cap p o lo hi a⟩

/-- Use only first marks on other lines with the very same pivot. Their angular
rank difference from the target is at least 2g and strictly less than (f+2)g,
always in the earlier direction. The list does not use the pivot coordinates.
The distance, erasure budget and radius may all grow with the sample. -/
theorem separated (C : ℕ) (cp : 0 < C) :
    ∃ b s f : ℕ, 0 < b ∧ b ≤ s ∧ 0 < f ∧
      ∃ r i : ℕ, ∃ D : Tests (Fin r), ∃ F : Tests (Fin i),
      ∀ {S : Finset ℝ²} {T : Finset Line} {x y z : Line → ℝ²} {h : ℝ}
        {v : Line → ℝ} {g : ℕ}, NonCollinearFor 5 (S : Set ℝ²) →
        Trio S T y x z → Ordered S T h v → s ≤ g → f*g ≤ S.card →
        ∀ A ⊆ T, ∃ B ⊆ A, C*(A \ B).card < S.card^2 ∧
          ∀ l ∈ B, ∀ W : Finset ℝ², b*(W.card+1) ≤ g →
            let X := inputs T A v y x ((f+2)*g) (2*g) l \ W
            z l ∈ menu D F X ∧
            (menu D F X).card ≤ cost D (cost F (cost D ((f+2)*g))) := by
  obtain ⟨b,s,f,bp,bs,fp,r,i,D,F,u⟩ := valid C cp
  refine ⟨b,s,f,bp,bs,fp,r,i,D,F,?_⟩
  intro S T x y z h v g cap p o lo hi A a
  let P := Direct D F T A v y x z (f*g) g b
  have gp := bp.trans_le (bs.trans lo)
  refine ⟨A.filter P,filter_subset ..,?_,?_⟩
  · have eq : A \ A.filter P = A.filter fun l => ¬ P l := by
      ext i
      simp only [mem_sdiff,mem_filter]
      tauto
    rw [eq]
    exact u cap p o lo hi A a
  intro l el W w
  obtain ⟨j,m⟩ := mem_filter.mp el
  refine ⟨?_,menu_count D F ((card_le_card sdiff_subset).trans
      (inputs_size p o a (a j) _ (by positivity)))⟩
  rw [show (f+2)*g = f*g+g+g by ring]
  exact m W w

end
end OrchardRoots.Gap

#print axioms OrchardRoots.Gap.valid
#print axioms OrchardRoots.Gap.separated
