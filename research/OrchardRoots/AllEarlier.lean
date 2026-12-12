import ZoneChart

/-!
# Counting all sample points in short windows of the selected lines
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


def Prior (T : Finset Line) (h : ℝ) (v : Line → ℝ) (m : ℕ)
    (p : ℝ²) (l : Line) (q : ℝ²) :=
  p ≠ q ∧ ∃ t, val h t (chart p) = val h t (chart q) ∧
    t < v l ∧ position T v p (v l) < position T v p t + m

def allInputs (S : Finset ℝ²) (T : Finset Line) (h : ℝ) (v : Line → ℝ)
    (m : ℕ) (y : Line → ℝ²) (l : Line) := S.filter (Prior T h v m (y l) l)

lemma prior_count (g : Good S h) (o : Ordered S T h v)
    (tr : Trio S T y x z) (a : A ⊆ T) (ep : p ∈ S) (eq : q ∈ S) (m : ℕ) :
    (A.filter fun l => y l = p ∧ Prior T h v m p l q).card ≤ m := by
  by_cases ex : ∃ t, val h t (chart p) = val h t (chart q)
  · obtain ⟨t,et⟩ := ex
    let n := position T v p t
    refine le_trans (b := (Ico n (n+m)).card) ?_ (by rw [Nat.card_Ico]; omega)
    apply card_le_card_of_injOn (fun l => position T v p (v l))
    · intro l j
      obtain ⟨_,_,ne,s,e,lt,sm⟩ := mem_filter.mp j
      rw [unique_time g ep eq ne e et] at lt sm
      exact mem_Ico.mpr ⟨position_mono T v p lt.le,sm⟩
    intro l el k ek u
    obtain ⟨e,b,_⟩ := mem_filter.mp el
    obtain ⟨j,c,_⟩ := mem_filter.mp ek
    exact position_inj o tr.sub ep (a e) (b ▸ (tr.pivot _ (a e)).2) (a j)
      (c ▸ (tr.pivot _ (a j)).2) u
  have z : (A.filter fun l => y l = p ∧ Prior T h v m p l q) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro l e
    obtain ⟨_,_,_,t,w,_⟩ := mem_filter.mp e
    exact ex ⟨t,w⟩
  simp [z]

theorem input_cost (g : Good S h) (o : Ordered S T h v)
    (tr : Trio S T y x z) (a : A ⊆ T) (m : ℕ) :
    ∑ l ∈ A, (allInputs S T h v m y l).card ≤ S.card^2*m := by
  let R := fun l (b : ℝ² × ℝ²) => y l = b.1 ∧ Prior T h v m b.1 l b.2
  calc
    _ ≤ ∑ l ∈ A, ((S ×ˢ S).filter (R l)).card := by
        refine sum_le_sum fun l el => ?_
        apply card_le_card_of_injOn (fun q => (y l,q))
        · intro q e
          obtain ⟨j,w⟩ := mem_filter.mp e
          exact mem_filter.mpr ⟨mem_product.mpr ⟨(tr.pivot _ (a el)).1,j⟩,rfl,w⟩
        exact fun _ _ _ _ u => congrArg Prod.snd u
    _ = ∑ b ∈ S ×ˢ S, (A.filter fun l => R l b).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ ≤ ∑ _ ∈ S ×ˢ S, m := sum_le_sum fun b e => prior_count g o tr a
        (mem_product.mp e).1 (mem_product.mp e).2 m
    _ = _ := by simp [sq]

lemma many_inputs (g : Good S h) (o : Ordered S T h v)
    (tr : Trio S T y x z) (a : A ⊆ T) (m M : ℕ) :
    (A.filter fun l => M < (allInputs S T h v m y l).card).card * (M+1) ≤ S.card^2*m := by
  let B := A.filter fun l => M < (allInputs S T h v m y l).card
  have b : B ⊆ T := (filter_subset ..).trans a
  refine le_trans ?_ (input_cost g o tr b m)
  rw [← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ e => (mem_filter.mp e).2

end
end OrchardRoots.Zone

#print axioms OrchardRoots.Zone.prior_count
#print axioms OrchardRoots.Zone.input_cost
#print axioms OrchardRoots.Zone.many_inputs
