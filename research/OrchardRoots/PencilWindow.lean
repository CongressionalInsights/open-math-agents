import PencilOrder
import StampCount

/-!
# A bounded window of previous lines through an exact original point
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S : Finset ℝ²} {T U : Finset Line} {p : ℝ²} {L M : Line} {h : ℝ}
variable {v : Line → ℝ} {m k r R C : ℕ}

def position (T : Finset Line) (v : Line → ℝ) (p : ℝ²) (t : ℝ) :=
  ((T.filter fun L => p ∈ L).filter fun L => v L < t).card

def past (T : Finset Line) (v : Line → ℝ) (m : ℕ) (p : ℝ²) (L : Line) :=
  T.filter fun M => p ∈ M ∧ v M < v L ∧
    position T v p (v L) < position T v p (v M) + m

lemma position_mono (T : Finset Line) (v : Line → ℝ) (p : ℝ²) :
    Monotone (position T v p) := by
  intro t u h
  apply card_le_card
  intro L hL
  obtain ⟨a,b⟩ := mem_filter.mp hL
  exact mem_filter.mpr ⟨a,b.trans_le h⟩

lemma position_lt {t : ℝ} (l : L ∈ T) (hp : p ∈ L) (lt : v L < t) :
    position T v p (v L) < position T v p t := by
  apply card_lt_card
  refine ⟨?_,fun w => ?_⟩
  · intro M hM
    obtain ⟨a,b⟩ := mem_filter.mp hM
    exact mem_filter.mpr ⟨a,b.trans lt⟩
  exact lt_irrefl _ (mem_filter.mp (w (mem_filter.mpr ⟨mem_filter.mpr ⟨l,hp⟩,lt⟩))).2

lemma position_inj (o : Ordered S T h v) (sub : ∀ l ∈ T, l ∈ four S) (hp : p ∈ S)
    (l : L ∈ T) (lp : p ∈ L) (k : M ∈ T) (kp : p ∈ M)
    (e : position T v p (v L) = position T v p (v M)) : L = M := by
  rcases lt_trichotomy (v L) (v M) with a|a|a
  · exact ((position_lt l lp a).ne e).elim
  · exact o.unique sub hp l lp k kp a
  exact ((position_lt k kp a).ne e.symm).elim

theorem past_size (o : Ordered S T h v) (sub : ∀ l ∈ T, l ∈ four S)
    (hp : p ∈ S) (L : Line) (m : ℕ) : (past T v m p L).card ≤ m := by
  let x := position T v p (v L)
  refine le_trans (b := (Ico (x-m) x).card) ?_ (by rw [Nat.card_Ico];omega)
  apply card_le_card_of_injOn (fun M => position T v p (v M))
  · intro M hM
    obtain ⟨a,b,c,d⟩ := mem_filter.mp hM
    exact mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr d.le,position_lt a b c⟩
  intro Q hQ M hM e
  obtain ⟨a,b,_⟩ := mem_filter.mp hQ
  obtain ⟨c,d,_⟩ := mem_filter.mp hM
  exact position_inj o sub hp a b c d e

def winding (T : Finset Line) (v : Line → ℝ) (t : ℕ → ℝ) (q : Pt) (i : ℕ) :=
  position T v (chart.symm q) (t i)

lemma meter_of_order (sub : ∀ l ∈ T, l ∈ four S)
    {t : ℕ → ℝ} (mt : Monotone t) :
    Meter (S.image chart) (winding T v t) := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  refine ⟨(position_mono T v _).comp mt,fun i => ?_⟩
  rw [card_image_of_injective _ chart.injective]
  unfold winding position
  rw [chart.symm_apply_apply]
  refine (card_filter_le ..).trans ?_
  have g := pencil_bound sub hp
  change 3*(T.filter fun L => p ∈ L).card ≤ S.card-1 at g
  omega

end
end OrchardRoots.History

#print axioms OrchardRoots.History.past_size
#print axioms OrchardRoots.History.meter_of_order
