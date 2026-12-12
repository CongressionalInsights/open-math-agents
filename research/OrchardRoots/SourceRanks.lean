import ManyCuts

/-!
# Disjoint source groups ordered by a linear projection
-/

namespace OrchardRoots.OneCurve
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Ordered Trio Marked)
open Cuts (level cuts cutsAt Expansion)

variable {S : Finset ℝ²} {T A : Finset Line} {h : ℝ}
  {x y z : Line → ℝ²} {v : Line → ℝ} {l j : Line} {p q : ℝ²}
  {m a d J H K r : ℕ} {g : ℝ → ℕ}

def key (h : ℝ) (p : ℝ²) := coord h (chart p)

def serial (S : Finset ℝ²) (h t : ℝ) :=
  (S.filter fun p => key h p < t).card

def group (S : Finset ℝ²) (h : ℝ) (m : ℕ) (t : ℝ) :=
  serial S h t / m

def friends (S : Finset ℝ²) (h : ℝ) (m : ℕ) (q : ℝ²) :=
  S.filter fun p => group S h m (key h p) = group S h m (key h q)

lemma group_mono (S : Finset ℝ²) (h : ℝ) (m : ℕ) : Monotone (group S h m) := by
  intro a b le
  apply Nat.div_le_div_right
  apply card_le_card
  exact fun _ e => mem_filter.mpr ⟨(mem_filter.mp e).1,(mem_filter.mp e).2.trans_le le⟩

lemma serial_lt (hp : p ∈ S) (lt : key h p < key h q) :
    serial S h (key h p) < serial S h (key h q) := by
  apply card_lt_card
  refine ⟨fun _ e => mem_filter.mpr ⟨(mem_filter.mp e).1,
    (mem_filter.mp e).2.trans lt⟩,fun bad => ?_⟩
  exact lt_irrefl _ (mem_filter.mp (bad (mem_filter.mpr ⟨hp,lt⟩))).2

lemma friends_size (inj : Set.InjOn (key h) (↑S)) (mp : 0 < m)
    (q : ℝ²) : (friends S h m q).card ≤ m := by
  let a := m*group S h m (key h q)
  refine le_trans (b := (Ico a (a+m)).card) ?_ (by rw [Nat.card_Ico];omega)
  apply card_le_card_of_injOn (fun p => serial S h (key h p))
  · intro p ep
    obtain ⟨_,e⟩ := mem_filter.mp ep
    apply mem_Ico.mpr
    unfold a
    rw [←e,← Nat.mul_succ]
    exact ⟨Nat.mul_div_le ..,Nat.lt_mul_div_succ _ mp⟩
  intro i ei k ek e
  have pi := (mem_filter.mp ei).1
  have pk := (mem_filter.mp ek).1
  rcases lt_trichotomy (key h i) (key h k) with lt|eq|lt
  · exact ((serial_lt pi lt).ne e).elim
  · exact inj pi pk eq
  exact ((serial_lt pk lt).ne e.symm).elim

lemma groups_few {α : Type*} (f : α → ℝ) (B : Finset α) (h : ℝ)
    (small : 2*J ≤ S.card) :
    J*(B.image fun l => group S h (2*J) (f l)).card ≤ S.card := by
  have sub : (B.image fun l => group S h (2*J) (f l)) ⊆ range (S.card/(2*J)+1) := by
    intro i e
    obtain ⟨j,_,rfl⟩ := mem_image.mp e
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (card_filter_le ..)))
  have c := Nat.mul_le_mul_left J (card_le_card sub)
  rw [card_range,Nat.mul_succ] at c
  have b := Nat.mul_div_le S.card (2*J)
  rw [mul_assoc] at b
  omega

end
end OrchardRoots.OneCurve

#print axioms OrchardRoots.OneCurve.friends_size
#print axioms OrchardRoots.OneCurve.groups_few
