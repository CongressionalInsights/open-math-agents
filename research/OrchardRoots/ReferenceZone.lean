import BankHit
import SingleCurve

/-!
# Uniform control in the zone of any reference wire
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

open Zone (Good relative relative_value allInputs Prior budget Wires)
variable {d M : ℕ} {F : Tests (Fin r)} {a : ℝ²} {ρ s : ℝ} {E : ℝ² → Finset ℝ²}

open Grouping (Close nearby unique)
variable {j i₀ : Line} {f : ℕ}

open scoped symmDiff
variable {b e N₀ : ℕ} {I : ℝ² → Finset (Finset ℝ²)} {τ σ : ℝ}

open Band (above Near Fits)
variable {Q : Finset ℝ²} {𝓕 : Finset (Finset ℝ²)} {j₁ j₂ : Line}

lemma tag_zone (sub : ∀ l ∈ T, l ∈ four S) (hits : ∀ l ∈ T, ∃ q ∈ S, q ∈ l ∧ q ∈ Q) :
    ∃ y x z, Trio S T y x z ∧ ∀ l ∈ T, x l ∈ Q := by
  have choose (l) (el : l ∈ T) :
      ∃ y x z : ℝ², (y ∈ S ∧ y ∈ l) ∧ (x ∈ S ∧ x ∈ l) ∧ (z ∈ S ∧ z ∈ l) ∧
        x ≠ y ∧ z ≠ y ∧ x ≠ z ∧ x ∈ Q := by
    obtain ⟨x,es,ex,root⟩ := hits l el
    let B := S.filter fun q => q ∈ l
    have bx : x ∈ B := mem_filter.mpr ⟨es,ex⟩
    have size : 1 < (B.erase x).card := by
      rw [card_erase_of_mem bx,show B.card = 4 from four_points (sub _ el)]
      decide
    obtain ⟨y,ey,z,ez,ne⟩ := one_lt_card.mp size
    obtain ⟨yx,by'⟩ := mem_erase.mp ey
    obtain ⟨zx,bz⟩ := mem_erase.mp ez
    exact ⟨y,x,z,mem_filter.mp by',⟨es,ex⟩,mem_filter.mp bz,yx.symm,ne.symm,zx.symm,root⟩
  choose! y x z q a b s t u v using choose
  exact ⟨y,x,z,⟨sub,q,a,b,s,t,u⟩,v⟩


/-- No common chosen pivot is required. Count actual four-point lines meeting Q
whose binary sign codes are within d of the reference wire at some time. -/
theorem reference_zone (C : ℕ) (cp : 0 < C) :
    ∃ M K : ℕ, 0 < M ∧
      ∀ {S Q : Finset ℝ²} {T : Finset Line} {d : ℕ}
        {v : Line → ℝ} {h : ℝ} {a : ℝ²}, M ≤ S.card → M ≤ d →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h → (∀ l ∈ T, l ∈ four S) →
        Ordered S T h v → Shallow S T h v a d → Q ⊆ S →
        (∀ l ∈ T, ∃ q ∈ S, q ∈ l ∧ q ∈ Q) →
        C*T.card ≤ S.card*d + K*(Q.card+1)*d := by
  let R := charge C
  let L := rounds R (4*R)
  have rp : 0 < R := by unfold R charge;positivity
  obtain ⟨t,tp,F,w⟩ := spans R (4*R) rp (by positivity)
  let M := t+8*R^2
  have mp : 0 < M := by unfold M; positivity
  refine ⟨M,C*bankRate F L M,mp,?_⟩
  intro S Q T d v h a ma md cap u sub o near qs hit
  obtain ⟨y,x,z,tr,witness⟩ := tag_zone sub hit
  obtain ⟨𝓕,lib⟩ := library u cap qs a d M
  let W := bank F L 𝓕
  have vs : T \ W ⊆ T := sdiff_subset
  have few : C*(T \ W).card ≤ S.card*d := by
    by_contra! high
    obtain ⟨l,j,e⟩ := bank_hit w lib u cap (OneCurve.restrict_trio tr vs)
      (fun l i => o _ (vs i)) (fun l i => near _ (vs i)) qs (fun l i => witness _ (vs i))
      mp ma md (Nat.le_add_right ..) high (Nat.le_add_left ..)
    exact (mem_sdiff.mp j).2 e
  have wt : W.card ≤ bankRate F L M*(Q.card+1)*d := bank_size lib F L md (mp.trans_le md)
  have size : T.card ≤ (T \ W).card + W.card :=
    (card_le_card (show T ⊆ T \ W ∪ W from fun _ e => mem_union.mpr
      (or_iff_not_imp_right.mpr fun z => mem_sdiff.mpr ⟨e,z⟩))).trans (card_union_le ..)
  refine (Nat.mul_le_mul_left _ size).trans ?_
  rw [mul_add]
  exact Nat.add_le_add few ((Nat.mul_le_mul_left _ wt).trans_eq (by ring))

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.reference_zone
