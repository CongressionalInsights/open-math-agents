import CommonLines
import PairBudget

/-!
# One invisible target cannot see many forbidden marks inside any one recoverable group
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


def Conflict (S : Finset ℝ²) (E : ℝ² → Finset ℝ²) (T : Finset Line)
    (v : Line → ℝ) (y : Line → ℝ²) (g : ℕ) (l j : Line) : Prop :=
  Earlier T v y g 1 l j ∧
    ∃ a ∈ S, a ∈ l ∧ a ≠ y l ∧ ∃ q ∈ E a, q ∈ S ∧ q ∈ j ∧ q ≠ y l

def Hidden (S : Finset ℝ²) (E : ℝ² → Finset ℝ²) (T : Finset Line)
    (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²) (g : ℕ)
    (F : Tests (Fin r)) (R : ℕ) (l : Line) :=
  ¬Visible S E T h 1 v g y F R l ∧ ¬Visible S E T h (-1) v g y F R l

lemma Conflict.close (c : Conflict S E T v y g l j) :
    Close y (index T v y) g j l := by
  obtain ⟨⟨eq,i,k⟩,_⟩ := c
  exact ⟨eq,by omega,k⟩

lemma prev (tr : Trio S T y x z) (o : Ordered S T h v)
    (ej : j ∈ T) (w : Earlier T v y g 1 l j)
    (a : q ∈ S) (b : q ∈ j) (ne : q ≠ y l) :
    q ∈ allInputs S T h v g y l := by
  obtain ⟨_,_,u,i⟩ := mem_filter.mp (w.past tr ej one_pos)
  have step := o j ej _ (tr.pivot _ ej).1 (tr.pivot _ ej).2 q a b
  rw [w.1] at step
  exact mem_filter.mpr ⟨a,ne.symm,v j,step,u,i⟩

def ally (S : Finset ℝ²) (y : Line → ℝ²) (l : Line) :=
  (S.filter fun a => a ∈ l).erase (y l)

def pool (S B : Finset ℝ²) (E : ℝ² → Finset ℝ²) (T : Finset Line)
    (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²) (g : ℕ) (l : Line) :=
  (ally S y l).biUnion fun a => (allInputs S T h v g y l ∩ E a) ∩ B

lemma pool_small (tr : Trio S T y x z) (u : Good S h) (el : l ∈ T)
    (hidden : Hidden S E T h v y g F R l)
    (reveal : ∀ Y ⊆ B, g ≤ H*Y.card → y l ∈ run F R Y) :
    H*(pool S B E T h v y g l).card ≤ 8*g := by
  have one (a : ℝ²) (ea : a ∈ ally S y l) :
      H*((allInputs S T h v g y l ∩ E a) ∩ B).card ≤ 2*g := by
    obtain ⟨ne,b⟩ := mem_erase.mp ea
    obtain ⟨aa,al⟩ := mem_filter.mp b
    have half_small (ρ : ℝ) (hide : ¬Visible S E T h ρ v g y F R l) :
        H*(half S (E a) T h ρ v g y l ∩ B).card ≤ g := by
      by_contra! w
      exact hide ⟨a,aa,al,ne,run_mono F R inter_subset_left
        (reveal _ inter_subset_right w.le)⟩
    have sub := inter_subset_inter (halves (v := v) (Y := E a) (m := g) u tr el) (Subset.refl B)
    rw [union_inter_distrib_right] at sub
    refine (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..))).trans ?_
    rw [mul_add,two_mul]
    exact Nat.add_le_add (half_small _ hidden.1) (half_small _ hidden.2)
  have n : (ally S y l).card ≤ 4 := (card_erase_le ..).trans_eq (four_points (tr.sub _ el))
  refine (Nat.mul_le_mul_left H card_biUnion_le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum one).trans ?_
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right (2*g) n).trans_eq (by ring)

lemma conflict_small (tr : Trio S T y x z) (o : Ordered S T h v)
    (u : Good S h) (el : l ∈ T) (vt : V ⊆ T)
    (hs : supports S B V)
    (hd : Hidden S E T h v y g F R l)
    (reveal : ∀ Y ⊆ B, g ≤ H*Y.card → y l ∈ run F R Y) :
    H*(V.filter (Conflict S E T v y g l)).card ≤ 8*g := by
  let D := pool S B E T h v y g l
  have r : V.filter (Conflict S E T v y g l) ⊆ D.image (fun q => line[ℝ,y l,q]) := by
    intro j e
    obtain ⟨i,w,a,aa,al,na,q,eq,b,c,d⟩ := mem_filter.mp e
    have e' := vt i
    have g : a ∈ ally S y l := mem_erase.mpr ⟨na,mem_filter.mpr ⟨aa,al⟩⟩
    have t : q ∈ D := mem_biUnion.mpr ⟨a,g,mem_inter.mpr
      ⟨mem_inter.mpr ⟨prev tr o e' w b c d,eq⟩,(hs _ i).2 _ b c⟩⟩
    exact mem_image.mpr ⟨q,t,line_through (tr.sub _ e')
      (w.1 ▸ (tr.pivot _ e').2) c d.symm⟩
  exact (Nat.mul_le_mul_left _ ((card_le_card r).trans card_image_le)).trans
    (pool_small tr u el hd reveal)

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.pool_small
#print axioms OrchardRoots.Broad.conflict_small
