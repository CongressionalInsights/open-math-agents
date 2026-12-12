import NeighborList

/-!
# At most two short exceptional ends per pivot interval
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

open History (position position_inj position_mono position_lt)

def margin (T : Finset Line) (v : Line → ℝ) (y : Line → ℝ²)
    (q : ℝ²) (u w : ℝ) (m : ℕ) :=
  T.filter fun l => y l = q ∧ u ≤ v l ∧ v l ≤ w ∧
    (position T v q (v l) < position T v q u + m ∨
     position T v q w < position T v q (v l) + m)

variable {q : ℝ²} {u w : ℝ}

lemma margin_bound (p : Trio S T y x z) (o : Ordered S T h v)
    (q : ℝ²) (u w : ℝ) (m : ℕ) : (margin T v y q u w m).card ≤ 2*m := by
  let a := position T v q u
  let d := position T v q w
  refine le_trans (b := (Ico a (a+m) ∪ Ico (d+1-m) (d+1)).card) ?_
    (card_union_le .. |>.trans (by rw [Nat.card_Ico,Nat.card_Ico];omega))
  apply card_le_card_of_injOn (fun j => position T v q (v j))
  · intro j hj
    obtain ⟨_,_,lo,hi,jh⟩ := mem_filter.mp hj
    apply mem_union.mpr
    rcases jh with g|g
    · exact Or.inl (mem_Ico.mpr ⟨position_mono _ _ _ lo,g⟩)
    · exact Or.inr (mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr g,
        Nat.lt_succ_of_le (position_mono _ _ _ hi)⟩)
  intro j hj k hk e
  obtain ⟨ej,rfl,_⟩ := mem_filter.mp hj
  obtain ⟨f,s,_⟩ := mem_filter.mp hk
  exact position_inj o p.sub (p.pivot _ ej).1 ej (p.pivot _ ej).2 f (s ▸ (p.pivot _ f).2) e

lemma margin_interior (a : l ∈ T)
    (eq : y l = q) (lo : u ≤ v l) (hi : v l ≤ w)
    (good : l ∉ margin T v y q u w m) (e : k ∈ near T v m y l) :
    u ≤ v k ∧ v k ≤ w := by
  subst q
  have d : position T v (y l) u + m ≤ position T v (y l) (v l) :=
    le_of_not_gt (fun bad => good (mem_filter.mpr ⟨a,rfl,lo,hi,Or.inl bad⟩))
  have f : position T v (y l) (v l) + m ≤ position T v (y l) w :=
    le_of_not_gt (fun bad => good (mem_filter.mpr ⟨a,rfl,lo,hi,Or.inr bad⟩))
  rcases (mem_filter.mp e).2.2 with g|g
  · obtain ⟨_,_,lt,c⟩ := mem_filter.mp g
    exact ⟨le_of_not_gt (fun bad => c.not_ge
      ((Nat.add_le_add_right (position_mono _ _ _ bad.le) _).trans d)),lt.le.trans hi⟩
  obtain ⟨_,_,lt,c⟩ := mem_filter.mp g
  exact ⟨lo.trans lt.le,le_of_not_gt (fun bad => c.not_ge
    (f.trans (position_mono _ _ _ bad.le)))⟩

end
end OrchardRoots.Cuts

#print axioms OrchardRoots.Cuts.margin_bound
#print axioms OrchardRoots.Cuts.margin_interior
