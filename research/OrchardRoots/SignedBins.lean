import BalanceVista
import UniformWindows
import SingleCurve
import AlmostEveryNeighbor

/-!
# Using either orientation in both the angular and the point order
-/

namespace OrchardRoots.Vista
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Trio Ordered Marked position)
open Zone (Good budget)
open Gap (index)
open OneCurve (key serial group friends)
open Broad (collisions Conflict seen)
open Belt (dist triangle)
open OrchardRoots.Flow (visible)
open scoped symmDiff
variable {S X Y : Finset ℝ²} {T U : Finset Line} {p q a : ℝ²}
    {y x z : Line → ℝ²} {l j k : Line} {v : Line → ℝ} {u h w s t b c : ℝ}
    {d g m n C J K N : ℕ} {B A : Line → ℕ}

def bin (c : ℝ) (n g i : ℕ) :=
  if 0 < c then i/g else n/g-i/g

lemma bin_le (c : ℝ) (le : m ≤ n) : bin c n g m ≤ n/g := by
  unfold bin
  split
  · exact Nat.div_le_div_right le
  exact Nat.sub_le ..

lemma bin_lt (cp : c ≠ 0) (a : m ≤ n) (b : d ≤ n)
    (test : t ≤ u → m ≤ d) (back : u ≤ t → d ≤ m)
    (lt : bin c n g m < bin c n g d) : c*t < c*u := by
  unfold bin at lt
  have ab : m/g ≤ n/g := Nat.div_le_div_right a
  have bb : d/g ≤ n/g := Nat.div_le_div_right b
  split at lt
  next e =>
    exact mul_lt_mul_of_pos_left (lt_of_not_ge fun h =>
      lt.not_ge (Nat.div_le_div_right (back h))) e
  next e =>
    have w : d/g < m/g := by omega
    exact mul_lt_mul_of_neg_left (lt_of_not_ge fun h =>
      w.not_ge (Nat.div_le_div_right (test h))) (lt_of_le_of_ne (not_lt.mp e) cp)

lemma bin_eq (a : m ≤ n) (b : d ≤ n)
    (eq : bin c n g m = bin c n g d) : m/g = d/g := by
  unfold bin at eq
  have ab : m/g ≤ n/g := Nat.div_le_div_right a
  have bb : d/g ≤ n/g := Nat.div_le_div_right b
  split at eq <;> omega

lemma within_bin (gp : 0 < g) (eq : m/g = d/g) : m < d+g := by
  have le := Nat.lt_mul_div_succ m gp
  rw [eq,Nat.mul_succ] at le
  exact le.trans_le (Nat.add_le_add_right (Nat.mul_div_le ..) _)

def sweepBin (T : Finset Line) (S : Finset ℝ²) (v : Line → ℝ) (y : Line → ℝ²)
    (b : ℝ) (g : ℕ) (j : Line) := bin b S.card g (index T v y j)

def pointBin (S : Finset ℝ²) (h c : ℝ) (x : Line → ℝ²)
    (g : ℕ) (j : Line) := bin c S.card g (serial S h (key h (x j)))

lemma rank_le (tr : Trio S T y x z) (e : j ∈ T) : index T v y j ≤ S.card := by
  apply le_trans (card_filter_le ..)
  have u := pencil_bound tr.sub (tr.pivot _ e).1
  change 3*(T.filter fun L => y j ∈ L).card ≤ S.card-1 at u
  omega

def Exceptions (h b c : ℝ) (v : Line → ℝ) (y x : Line → ℝ²) (l j : Line) :=
  y j = y l ∧ b*v l < b*v j ∧ c*key h (x j) < c*key h (x l)

lemma signed_price (tr : Trio S T y x z) (bp : b ≠ 0) (cp : c ≠ 0)
    (err : ∀ l ∈ T, (T.filter (Exceptions h b c v y x l)).card ≤ d) (g : ℕ) :
    Price T y (sweepBin T S v y b g) (pointBin S h c x g) d := by
  intro l el
  refine le_trans (card_le_card ?_) (err l el)
  intro j ej
  obtain ⟨a,e,r,u⟩ := mem_filter.mp ej
  refine mem_filter.mpr ⟨a,e,bin_lt bp (rank_le tr el) (rank_le tr a) ?_ ?_ r,
    bin_lt cp (card_filter_le ..) (card_filter_le ..) ?_ ?_ u⟩
  · unfold index
    rw [e]
    exact fun e => History.position_mono T v _ e
  · unfold index
    rw [e]
    exact fun e => History.position_mono T v _ e
  · intro le
    exact card_le_card fun _ i => mem_filter.mpr ⟨(mem_filter.mp i).1,(mem_filter.mp i).2.trans_le le⟩
  intro le
  exact card_le_card fun _ i => mem_filter.mpr ⟨(mem_filter.mp i).1,(mem_filter.mp i).2.trans_le le⟩

end
end OrchardRoots.Vista

#print axioms OrchardRoots.Vista.bin_lt
#print axioms OrchardRoots.Vista.bin_eq
#print axioms OrchardRoots.Vista.signed_price
