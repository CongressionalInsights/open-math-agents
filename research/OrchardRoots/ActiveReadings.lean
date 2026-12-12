import AllEarlier

/-!
# From the actual earlier marks to a shallow level at their common pivot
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


lemma transition {α : Type} {f : Wires α} {p q : α}
    (lo : f.value q t ≤ f.value p t) (hi : f.value p t' < f.value q t')
    (l : t ≤ t') : ∃ s, t ≤ s ∧ s < t' ∧ f.value p s = f.value q s := by
  have d : f.speed p < f.speed q := by
    by_contra! e
    unfold Wires.value at lo hi
    nlinarith only [lo,hi,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr l)]
  have h := meet_value d.ne
  refine ⟨_,?_,lt_of_not_ge (fun b => hi.not_ge (before d.le h b)),h⟩
  by_contra! g
  unfold Wires.value at h lo
  nlinarith only [h,lo,mul_pos (sub_pos.mpr d) (sub_pos.mpr g)]

lemma relative_eq (tr : Trio S T y x z) (o : Ordered S T h v) (el : l ∈ T)
    (ρ : ℝ) : (relative h ρ (x l)).value (y l) (v l) = 0 := by
  rw [relative_value,o l el _ (tr.pivot _ el).1 (tr.pivot _ el).2 _
    (tr.first _ el).1 (tr.first _ el).2, sub_self, mul_zero]

lemma active_sub (tr : Trio S T y x z) (o : Ordered S T h v) (el : l ∈ T)
    (e : Y ⊆ S) (r : ρ ≠ 0) (time : t ≤ v l)
    (width : position T v (y l) (v l) < position T v (y l) t + m) :
    let J := relative h ρ (x l)
    J.below (J.act Y (v l)) t (J.value (y l) t) ⊆ allInputs S T h v m y l := by
  intro J p ep
  obtain ⟨a,b⟩ := mem_filter.mp ep
  obtain ⟨c,d⟩ := mem_filter.mp a
  have pos : J.value (y l) (v l) < J.value p (v l) :=
    (relative_eq tr o el ρ).trans_lt d
  obtain ⟨s,ts,le,eq⟩ := transition b pos time
  refine mem_filter.mpr ⟨e c,?_,s,?_,le,
    width.trans_le (Nat.add_le_add (position_mono T v (y l) ts) le_rfl)⟩
  · exact fun g => (ne_of_lt pos) (congrArg (fun x => J.value x (v l)) g)
  dsimp only [J] at eq
  rw [relative_value,relative_value] at eq
  exact sub_left_inj.mp (mul_left_cancel₀ r eq)

def Forward (h ρ : ℝ) (A : Finset Line) (x y : Line → ℝ²) :=
  ∀ j ∈ A, 0 < ρ * (coord h (chart (x j)) - coord h (chart (y j)))

lemma earlier_move (tr : Trio S T y x z) (o : Ordered S T h v)
    (a : A ⊆ T) (j : k ∈ A) (same : y k = y l)
    (forward : Forward h ρ A x y) (t : ℝ) :
    let J := relative h ρ (x l)
    J.value (x k) t - J.value (y l) t =
      (t-v k)*(ρ*(coord h (chart (x k))-coord h (chart (y k)))) ∧
    0 < ρ*(coord h (chart (x k))-coord h (chart (y k))) := by
  refine ⟨?_,forward k j⟩
  have e := a j
  have g := o _ e _ (tr.first _ e).1 (tr.first _ e).2 _ (tr.pivot _ e).1 (tr.pivot _ e).2
  rw [relative_value, relative_value,←same]
  unfold Sweep.val at *
  linear_combination ρ*g

theorem window_between (tr : Trio S T y x z) (o : Ordered S T h v)
    (a : A ⊆ T) (el : l ∈ T) (e : Y ⊆ S) (r : ρ ≠ 0)
    (forward : Forward h ρ A x y) (mp : 0 < m) (dp : 0 < d) :
    let J := relative h ρ (x l)
    ∃ t : ℝ, inputs T A v y x m d l ∩ Y ⊆ J.below (J.act Y (v l)) t (J.value (y l) t) ∧
      J.below (J.act Y (v l)) t (J.value (y l) t) ⊆ allInputs S T h v m y l := by
  let G := A.filter (Earlier T v y m d l)
  let J := relative h ρ (x l)
  rcases G.eq_empty_or_nonempty with w|w
  · refine ⟨v l,?_,active_sub tr o el e r le_rfl (Nat.lt_add_of_pos_right mp)⟩
    change G.image x ∩ Y ⊆ _
    simp [w]
  obtain ⟨i,g,best⟩ := exists_min_image G v w
  obtain ⟨ai,ee⟩ := mem_filter.mp g
  obtain ⟨_,_,lt,lt'⟩ := mem_filter.mp (ee.past tr (a ai) dp)
  refine ⟨v i,?_,active_sub tr o el e r lt.le lt'⟩
  intro p ep
  obtain ⟨h,c⟩ := mem_inter.mp ep
  obtain ⟨k,j,rfl⟩ := mem_image.mp h
  obtain ⟨ak,ek⟩ := mem_filter.mp j
  obtain ⟨_,_,lq,_⟩ := mem_filter.mp (ek.past tr (a ak) dp)
  obtain ⟨u,rp⟩ := earlier_move tr o a ak ek.1 forward (v l)
  have t := (sub_pos.mpr lq)
  have pos : 0 < J.value (x k) (v l) - J.value (y l) (v l) := u.symm ▸ mul_pos t rp
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨c,
    (relative_eq tr o el ρ).symm.trans_lt (sub_pos.mp pos)⟩,?_⟩
  apply sub_nonpos.mp
  rw [(earlier_move tr o a ak ek.1 forward (v i)).1]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (best k j)) rp.le

end
end OrchardRoots.Zone

#print axioms OrchardRoots.Zone.transition
#print axioms OrchardRoots.Zone.window_between
