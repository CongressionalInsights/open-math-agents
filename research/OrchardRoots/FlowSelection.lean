import PairTraffic
import NearDensity

/-!
# Many neighboring pairs of lines with bounded uses of every cross pair
-/

namespace OrchardRoots.Flow
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Trio Ordered Marked)
open Zone (Good relative budget)
open Broad (seen Shallow)
open Freeze (touches)
open Belt (dist triangle)
open scoped symmDiff

variable {S A B Q X Y : Finset ℝ²} {T U V W : Finset Line}
  {x y z : Line → ℝ²} {p q a : ℝ²} {l j k : Line} {h : ℝ} {v : Line → ℝ}
  {m n d H L M K C R : ℕ} {E : ℝ² → Finset ℝ²} {s t : ℝ}
variable {P G F : Finset (Line × Line)} {w : Line × Line} {J : ℕ}


lemma trim {U' : Finset (Line × Line)} (b : S.card^2*d^2 ≤ K*P.card)
    (h₁ : 6*K*G.card < S.card^2*d^2)
    (h₂ : 6*K*F.card < S.card^2*d^2)
    (h₃ : 6*K*U'.card < S.card^2*d^2) :
    S.card^2*d^2 ≤ 2*K*(P \ (G ∪ (F ∪ U'))).card := by
  have z : P ⊆ (P \ (G ∪ (F ∪ U'))) ∪ (G ∪ (F ∪ U')) := by
    intro w e
    by_cases c : w ∈ G ∪ (F ∪ U')
    · exact mem_union_right _ c
    exact mem_union_left _ (mem_sdiff.mpr ⟨e,c⟩)
  have y := (card_le_card z).trans ((card_union_le ..).trans
    (Nat.add_le_add_left ((card_union_le ..).trans
      (Nat.add_le_add_left (card_union_le ..) _)) _))
  have a := b.trans (Nat.mul_le_mul_left _ y)
  simp only [mul_add] at a
  rw [mul_assoc] at h₁ h₂ h₃ ⊢
  omega

theorem frequent_pairs (C : ℕ) (cp : 0 < C) :
    ∃ J H : ℕ, 0 < J ∧ 0 < H ∧
      ∀ {S : Finset ℝ²} {T : Finset Line} {d : ℕ} {E : ℝ² → Finset ℝ²}
        {v : Line → ℝ} {h : ℝ} {y : Line → ℝ²}, J ≤ d → d ≤ S.card →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h → (∀ l ∈ T, l ∈ four S) →
        Ordered S T h v → Marked S T y → S.card^2 ≤ C*T.card → (∀ a ∈ S, E a ⊆ S) →
        J*budget E S ≤ S.card^2 →
        ∃ G ⊆ neighbors S T h v y d, S.card^2*d^2 ≤ 2*scaleCost C*G.card ∧
          ∀ w ∈ G, ∀ a ∈ S, a ∈ w.1 → ∀ q ∈ S, q ∈ w.2 →
            a ≠ q ∧ q ∉ E a ∧ weight (neighbors S T h v y d) a q ≤ H*d^2 := by
  obtain ⟨M,L,_,lp,upp⟩ := close_size
  obtain ⟨j,jp,small⟩ := few_linked (6*scaleCost C) (by unfold scaleCost;positivity)
  refine ⟨j+M+26,j*16*L,by omega,by positivity,?_⟩
  intro S T d E v h y md ds cap u sub o mark dense es b
  let P := neighbors S T h v y d
  let D := heavy S P (j*16*L) d
  let I := fun a : ℝ² => ({a} : Finset ℝ²)
  let Bad := affected S T h v y d
  have fb {E : ℝ² → Finset ℝ²} := small (E := E) (by omega : j ≤ S.card) (by omega : j ≤ d) cap u sub o mark
  have e₁ := fb es ((Nat.mul_le_mul_right _ (show j ≤ j+M+26 by omega)).trans b)
  have pu : P ⊆ T ×ˢ T := filter_subset ..
  have n := upp (by omega : M ≤ S.card) (by omega : M ≤ d) cap u sub o mark
  have e₂ := fb (E := D) (fun _ _ => filter_subset ..)
    (heavy_bound sub pu n (by omega) j)
  have e₃ := fb (E := I) (fun _ i => singleton_subset_iff.mpr i)
    (by simp [Zone.budget,I,sq]; exact Nat.mul_le_mul_right _ (by omega))
  have low := near_density u cap mark dense (by omega : 26 ≤ d) ds v
  refine ⟨P \ (Bad E ∪ (Bad D ∪ Bad I)),sdiff_subset,trim low e₁ e₂ e₃,?_⟩
  intro w ew a ea aw q eq qw
  obtain ⟨c,z⟩ := mem_sdiff.mp ew
  have hit (R : ℝ² → Finset ℝ²) (r : q ∈ R a) : w ∈ Bad R :=
    mem_filter.mpr ⟨c,a,ea,aw,q,r,qw⟩
  refine ⟨fun e => z (mem_union_right _ (mem_union_right _ (hit I (mem_singleton.mpr e.symm)))),
    fun e => z (mem_union_left _ (hit E e)),?_⟩
  exact le_of_not_gt fun e => z (mem_union_right _ (mem_union_left _ (hit D (mem_filter.mpr ⟨eq,e⟩))))

end
end OrchardRoots.Flow

#print axioms OrchardRoots.Flow.trim
#print axioms OrchardRoots.Flow.frequent_pairs
