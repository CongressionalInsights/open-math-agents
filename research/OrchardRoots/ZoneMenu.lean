import ActiveReadings

/-!
# One linear list for a given input pool across all choices of pivot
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


lemma menu_mono (D : Tests (Fin r)) (F : Tests (Fin i)) : Monotone (menu D F) := by
  intro A B e
  exact Gap.step_mono D (Gap.step_mono F (Gap.step_mono D e))

def factor (D : Tests (Fin r)) (F : Tests (Fin i)) (M : ℕ) :=
  rate (M+4) * cost D (cost F (cost D (2*(M+4))))

theorem common_list (D : Tests (Fin r)) (F : Tests (Fin i)) (M : ℕ)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (u : Good S h)
    (n : ρ ≠ 0) (a : ℝ²) (e : Y ⊆ S) :
    ∃ Z : Finset ℝ², Z.card ≤ (Y.card+1)*factor D F M ∧
      ∀ {T A : Finset Line} {x y z : Line → ℝ²} {v : Line → ℝ}
        {m d : ℕ} {l : Line},
        Trio S T y x z → Ordered S T h v → A ⊆ T → Forward h ρ A x y →
        0 < m → 0 < d → l ∈ T → x l = a →
        (allInputs S T h v m y l).card ≤ M →
        menu D F (inputs T A v y x m d l ∩ Y) ⊆ Z := by
  obtain ⟨R,l,size,c⟩ := shallow_windows ((relative_inj u n a).mono (coe_subset.mpr e))
    ((relative_cap cap n a h).subset e) M
  let b := cost D (cost F (cost D (2*(M+4))))
  refine ⟨R.biUnion (menu D F),?_,?_⟩
  · have g : (R.biUnion (menu D F)).card ≤ R.card*b :=
      card_biUnion_le_card_mul _ _ _ fun B a => Gap.menu_count D F (size B a)
    exact (g.trans (Nat.mul_le_mul_right b l)).trans_eq (mul_assoc ..)
  intro T A x y z v m d l p o at' f mp dp el ex good
  subst a
  obtain ⟨t,left,right⟩ := window_between p o at' el e n f mp dp
  obtain ⟨H,j,q⟩ := c _ _ _ ((card_le_card right).trans good)
  exact fun _ h => mem_biUnion.mpr ⟨H,j,menu_mono D F (left.trans q) h⟩

def Resident (D : Tests (Fin r)) (F : Tests (Fin i)) (T A : Finset Line)
    (v : Line → ℝ) (y x z : Line → ℝ²) (m d : ℕ) (E : ℝ² → Finset ℝ²) (l : Line) :=
  z l ∈ menu D F (inputs T A v y x m d l ∩ E (x l))

theorem one_charge (D : Tests (Fin r)) (F : Tests (Fin i))
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (u : Good S h)
    (p : Trio S T y x z) (o : Ordered S T h v)
    (n : ρ ≠ 0) (a : A ⊆ T) (forward : Forward h ρ A x y)
    (mp : 0 < m) (dp : 0 < d) (sub : V ⊆ T)
    (light : ∀ l ∈ V, (allInputs S T h v m y l).card ≤ M)
    (e : E q ⊆ S) :
    (V.filter fun l => x l = q ∧ Resident D F T A v y x z m d E l).card ≤
      ((E q).card+1)*factor D F M := by
  obtain ⟨Z,k,l⟩ := common_list D F M cap u n q e
  refine le_trans ?_ k
  apply card_le_card_of_injOn z
  · intro j h
    obtain ⟨ev,eq,r⟩ := mem_filter.mp h
    refine l p o a forward mp dp (sub ev) eq (light _ ev) ?_
    rw [←eq]
    exact r
  intro j ej l el w
  obtain ⟨aj,eqj,_⟩ := mem_filter.mp ej
  obtain ⟨al,eql,_⟩ := mem_filter.mp el
  exact p.unique (sub aj) (sub al) (eqj.trans eql.symm) w

end
end OrchardRoots.Zone

#print axioms OrchardRoots.Zone.common_list
#print axioms OrchardRoots.Zone.one_charge
