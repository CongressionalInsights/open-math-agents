import PositiveInputs

/-!
# Extracting a subconfiguration with large cuts in one angular cell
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


def ratio (C : ℕ) := 1820*C
def width (C : ℕ) := 4*zoneRate C*(ratio C)^2

lemma positive (cp : 0 < C) : 0 < ratio C ∧ 0 < width C := by
  unfold width ratio zoneRate
  constructor <;> positivity

lemma inside_cell (sub : ∀ l ∈ T, l ∈ four S) (at' : A₀ ⊆ T) (mp : 0 < m)
    (large : m^2 ≤ 10*C*(inZone P c A₀).card) :
    ∃ B U, Piece (sample P c) (inZone P c A₀) m (ratio C) B U := by
  have all (l) (e : l ∈ inZone P c A₀) : l ∈ four (sample P c) := Window.in_sample_four P c at' sub e
  have p := Nat.pow_pos (n := 2) mp
  obtain ⟨l,el⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (p.trans_le large))
  obtain ⟨q,eq,_⟩ := Track.third_point (all l el) 0 0
  refine select_piece all ⟨q,eq⟩ ?_
  have n := size_sample P c
  calc
    bill m (sample P c) ≤ m*(13*m) + (13*m)^2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ n) (Nat.pow_le_pow_left n _)
    _ = 182*m^2 := by ring
    _ ≤ 182*(10*C*(inZone P c A₀).card) := Nat.mul_le_mul_left _ large
    _ = _ := by unfold ratio; ring

lemma Piece.rich (u : Piece S T m R B U) : m^2 ≤ R^2*U.card := by
  have lo : m*B.card ≤ R*U.card := (Nat.le_add_right ..).trans u.mass
  calc
    _ = m*m := sq m
    _ ≤ m*(R*B.card) := Nat.mul_le_mul_left m u.large
    _ = R*(m*B.card) := by ring
    _ ≤ R*(R*U.card) := Nat.mul_le_mul_left _ lo
    _ = _ := by ring

lemma many_keys (P : Partition S T v m y) (at' : A₀ ⊆ T)
    (u : Piece (sample P c) (inZone P c A₀) m (ratio C) B U)
    (lim : ((T.image P.key).filter fun a => zone a = c).card ≤ zoneRate C*m)
    (mp : 0 < m) (mg : m = width C*g) :
    ∃ V ⊆ U, 4*g ≤ V.card ∧ ∀ l ∈ V, ∀ k ∈ V, P.key l = P.key k := by
  let J := (T.image P.key).filter fun a => zone a = c
  have f : Set.MapsTo P.key ↑U ↑J := fun l el => mem_filter.mpr
    ⟨mem_image_of_mem _ (at' (mem_filter.mp (u.sub el)).1),(mem_filter.mp (u.sub el)).2⟩
  have nu := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.pow_pos (n := 2) mp).trans_le u.rich))
  obtain ⟨j,e,best⟩ := exists_max_image J (fun a => (U.filter fun l => P.key l = a).card)
    (by obtain ⟨l,g⟩ := nu;exact ⟨_,f g⟩)
  let V := U.filter fun l => P.key l = j
  have n : U.card ≤ zoneRate C*m*V.card := by
    have h : U.card ≤ J.card*V.card := by
      rw [card_eq_sum_card_fiberwise f]
      exact (sum_le_sum best).trans_eq (by rw [sum_const,smul_eq_mul])
    exact h.trans (Nat.mul_le_mul_right _ lim)
  refine ⟨V,filter_subset ..,?_,fun _ a _ b => (mem_filter.mp a).2.trans (mem_filter.mp b).2.symm⟩
  have cp : 0 < C := by
    by_contra! t
    rw [Nat.eq_zero_of_le_zero t] at mg
    simp [width,zoneRate] at mg
    omega
  have p : 0 < (ratio C)^2*(zoneRate C*m) := by unfold ratio zoneRate;positivity
  apply Nat.le_of_mul_le_mul_left _ p
  calc
    _ = m^2 := by
      conv => rhs; rw [sq];lhs;rw [mg]
      unfold width
      ring
    _ ≤ _ := u.rich.trans ((Nat.mul_le_mul_left _ n).trans_eq (mul_assoc ..).symm)

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.inside_cell
#print axioms OrchardRoots.Broad.Piece.rich
#print axioms OrchardRoots.Broad.many_keys
