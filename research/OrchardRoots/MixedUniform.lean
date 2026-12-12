import MixedPast

/-!
# One menu works at every admissible scale of the missing interval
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

lemma inputs_mono (e : A ⊆ U) :
    inputs T A v y x m d l ⊆ inputs T U v y x m d l :=
  image_mono _ (filter_subset_filter _ e)

lemma inferred.larger (e : inferred F T A v y x z m g l q) (sub : A ⊆ U) :
    inferred F T U v y x z m g l q := by
  intro W hw
  apply step_mono F _ (e W hw)
  exact sdiff_subset_sdiff (union_subset_union (inputs_mono sub) (inputs_mono sub)) Subset.rfl

lemma EitherMark.larger (e : EitherMark F T A v y x z m g l) (sub : A ⊆ U) :
    EitherMark F T U v y x z m g l :=
  e.imp (fun h => h.larger sub) (fun h => h.larger sub)

def Mixed (F : Tests (Fin i)) (C s f : ℕ) : Prop :=
  ∀ {S : Finset ℝ²} {T : Finset Line} {x y z : Line → ℝ²} {h : ℝ}
    {v : Line → ℝ} {g : ℕ}, NonCollinearFor 5 (S : Set ℝ²) →
    Trio S T y x z → Ordered S T h v → s ≤ g → f*g ≤ S.card →
    ∀ A ⊆ T, C*(A.filter fun l => ¬EitherMark F T A v y x z (f*g) g l).card < S.card^2

theorem mixed (C : ℕ) (cp : 0 < C) :
    ∃ s f : ℕ, 0 < s ∧ 0 < f ∧ ∃ i : ℕ, ∃ F : Tests (Fin i), Mixed F C s f := by
  obtain ⟨K,kp,ex⟩ := Window.extraction (26 + Window.zoneRate C) (10*C) (by omega)
    (by positivity)
  have rp : 0 < rate K := by unfold rate;positivity
  obtain ⟨d,_,F,reg,_⟩ := Recover.works _ rp
  let f := Window.unitCost K * 9
  have fp : 0 < f := by unfold f Window.unitCost;positivity
  refine ⟨2*K*d+1,f,by omega,fp,_,F,?_⟩
  intro S T x y z h v g cap p o lo hi A ta
  by_contra! mass
  have gp : 0 < g := by omega
  have mp : 0 < f*g := Nat.mul_pos fp gp
  have en : 2*K*d ≤ f*g := (Nat.le_of_succ_le lo).trans (Nat.le_mul_of_pos_left g fp)
  obtain ⟨P⟩ := History.partition cap o p.sub p.pivot mp hi
  obtain ⟨V,e,w,B,U,a,r⟩ := Window.cross_pairs p P ex
    ((filter_subset ..).trans ta) (mp.trans_le hi) mp mass
  obtain ⟨l,el,ok⟩ := one_of_two p o cap P r mp kp gp ((filter_subset ..).trans ta) e a w reg en
    (by unfold f;rw [mul_assoc])
  exact (mem_filter.mp el).2 (ok.larger (filter_subset ..))

end
end OrchardRoots.Gap

#print axioms OrchardRoots.Gap.mixed
