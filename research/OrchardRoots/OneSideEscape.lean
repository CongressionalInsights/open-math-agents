import EscapeCost

/-!
# Almost every target needs many earlier marks outside its pool
-/

namespace OrchardRoots.Zone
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

open History (position position_mono position_inj position_lt)
open Gap (menu step cost inputs Earlier)
open Wires
variable {d M i g f : ℕ} {F : Tests (Fin i)} {a p q : ℝ²} {ρ t t' : ℝ}
    {E : ℝ² → Finset ℝ²} {Y : Finset ℝ²}


def width (f g : ℕ) := f*g + g + g

lemma too_many (u : Good S h) (o : Ordered S T h v)
    (p : Trio S T y x z) (a : A ⊆ T) (mp : 0 < m) (C : ℕ) :
    C*(A.filter fun l => C*m < (allInputs S T h v m y l).card).card ≤ S.card^2 := by
  have e := many_inputs u o p a m (C*m)
  apply Nat.le_of_mul_le_mul_right _ mp
  rw [mul_comm C, mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.le_succ (C*m))).trans e

theorem one_side (reg : Gap.Valid D F C b s f)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (u : Good S h)
    (p : Trio S T y x z) (o : Ordered S T h v) (lo : s ≤ g) (gp : 0 < g)
    (hi : f*g ≤ S.card) (n : ρ ≠ 0) (a : A ⊆ T) (forward : Forward h ρ A x y)
    (e : ∀ q ∈ S, E q ⊆ S)
    (sz : C*factor D F (C*width f g) ≤ S.card)
    (mass : C*factor D F (C*width f g)*budget E S ≤ S.card^2) :
    C*(A.filter (Trapped T A v y x (width f g) (2*g) b g E)).card < 4*S.card^2 := by
  let m := width f g
  let M := C*m
  let P := Trapped T A v y x m (2*g) b g E
  let R := Gap.Direct D F T A v y x z (f*g) g b
  let L := fun l => M < (allInputs S T h v m y l).card
  let V := A.filter fun l => ¬ L l
  let Y := Resident D F T A v y x z m (2*g) E
  have mp : 0 < m := by unfold m width; omega
  have vsub : V ⊆ T := (filter_subset ..).trans a
  have vsmall (l) (j : l ∈ V) : (allInputs S T h v m y l).card ≤ M :=
    le_of_not_gt (mem_filter.mp j).2
  have j₁ : C*(A.filter fun l => ¬ R l).card < S.card^2 := reg cap p o lo hi A a
  have j₂ : C*(A.filter L).card ≤ S.card^2 := too_many u o p a mp C
  have j₃ : C*(V.filter Y).card ≤ 2*S.card^2 :=
    small_pool sz mass (sum_charge D F cap u p o n a forward mp (by positivity) vsub vsmall e)
  have sub : A.filter P ⊆ (A.filter fun l => ¬ R l) ∪ A.filter L ∪ V.filter Y := by
    intro l j
    obtain ⟨el,t⟩ := mem_filter.mp j
    by_cases hl : L l
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨el,hl⟩))
    by_cases h : R l
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨el,hl⟩,trapped_resident h t⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨el,h⟩))
  have le := Nat.mul_le_mul_left C ((card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) le_rfl)))
  rw [mul_add,mul_add] at le
  exact le.trans_lt (by omega)

end
end OrchardRoots.Zone

#print axioms OrchardRoots.Zone.too_many
#print axioms OrchardRoots.Zone.one_side
