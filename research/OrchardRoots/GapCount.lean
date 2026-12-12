import ComposePast

/-!
# Three exceptional sets pay for directed recovery across the gap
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

lemma direct_count (u : Uniform D (3*C) b s) (mf : Mixed F (3*C) d f)
    (bp : 0 < b) (fp : 0 < f) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (p : Trio S T y x z) (o : Ordered S T h v) (lo : max s d ≤ g)
    (hi : f*g ≤ S.card) (ta : A ⊆ T) :
    C*(A.filter fun l => ¬ Direct D F T A v y x z (f*g) g b l).card < S.card^2 := by
  let bad := A.filter fun l => ¬ Direct D F T A v y x z (f*g) g b l
  let R := Reads T A v y x z D g b
  let V := bad.filter R
  let E := EitherMark F T V v y x z (f*g) g
  let U := V.filter E
  have ba : bad ⊆ A := filter_subset ..
  have vb : V ⊆ bad := filter_subset ..
  have va := vb.trans ba
  have uv : U ⊆ V := filter_subset ..
  have ut := uv.trans (va.trans ta)
  have lg : s ≤ g := (le_max_left ..).trans lo
  have hg : g ≤ S.card := (Nat.le_mul_of_pos_left g fp).trans hi
  have one (j) (ej : j ∈ V) : Reads T A v y x z D g b j := (mem_filter.mp ej).2
  have xs (l) (el : l ∈ U) : inferred F T V v y x z (f*g) g l (x l) := by
    have pick : EitherMark F T V v y x z (f*g) g l := (mem_filter.mp el).2
    exact pick.resolve_right (fun a => (mem_filter.mp (vb (uv el))).2 (direct_z bp va one a))
  have h₁ : 3*C*(bad.filter fun l => ¬ R l).card < S.card^2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ ba)))
      (u.few cap p o lg hg ta)
  have h₂ : 3*C*(V.filter fun l => ¬ E l).card < S.card^2 :=
    mf cap p o ((le_max_right ..).trans lo) hi _ (va.trans ta)
  have h₃ : 3*C*U.card < S.card^2 := by
    have eq : (U.filter fun l => ¬ Reads T U v y x z D g b l) = U :=
      filter_eq_self.mpr fun _ e r =>
        (mem_filter.mp (vb (uv e))).2 (direct_x bp va one xs r)
    simpa only [eq] using u.few cap p o lg hg ut
  have id₁ : V.card + (bad.filter fun l => ¬ R l).card = bad.card :=
    card_filter_add_card_filter_not R
  have id₂ : U.card + (V.filter fun l => ¬ E l).card = V.card :=
    card_filter_add_card_filter_not E
  change C*bad.card < _
  rw [←id₁,←id₂,mul_add,mul_add]
  rw [mul_assoc] at h₁ h₂ h₃
  omega

end
end OrchardRoots.Gap

#print axioms OrchardRoots.Gap.direct_count
