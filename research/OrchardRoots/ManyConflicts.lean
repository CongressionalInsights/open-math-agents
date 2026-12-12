import ArmPairs

/-!
# Double counting by the earlier line first, with no chosen subfamily of pairs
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


def ample (C f : ℕ) := 16*C*(f+1)
def loaded (S : Finset ℝ²) (E : ℝ² → Finset ℝ²) (T U : Finset Line)
    (v : Line → ℝ) (y : Line → ℝ²) (g C : ℕ) (j : Line) :=
  g ≤ C*(U.filter fun l => Conflict S E T v y g l j).card

lemma surround (w : Earlier T v y m (2*g) k j) (e : Conflict S E T v y g l j) :
    Close y (index T v y) (m+g) l k := by
  obtain ⟨a,b,c⟩ := w
  obtain ⟨⟨d,r,s⟩,_⟩ := e
  exact ⟨d.symm.trans a,by omega,by omega⟩

lemma unloaded (tr : Trio S T y x z) (o : Ordered S T h v)
    (u : Good S h) (ut : U ⊆ T) (hd : ∀ l ∈ U, Hidden S E T h v y g F R l)
    (sub : A₀ ⊆ T) (ek : k ∈ T)
    (heavy : ∀ j ∈ A₀, loaded S E T U v y g C j)
    (cp : 0 < C) (gp : 0 < g) (mg : m = f*g) :
    ¬Robust S T A₀ v y m g (ample C f) R F k := by
  rintro ⟨V,va,n,prev,B,_,_,hs,all⟩
  let G := Conflict S E T v y g
  let W := U.filter fun l => Close y (index T v y) (m+g) l k
  have s : W.card ≤ 2*(m+g) := nearby (unique tr o Subset.rfl) ut _ _
  have v : supports S B V := fun j a => hs _ (mem_insert_of_mem a)
  have high (j) (ej : j ∈ V) : g ≤ C*(W.filter fun l => G l j).card := by
    refine (heavy j (va ej)).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro l e
    obtain ⟨a,c⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,surround (prev j ej) c⟩,c⟩
  have low (l) (el : l ∈ W) : ample C f * (V.filter (G l)).card ≤ 8*g := by
    obtain ⟨e,d⟩ := mem_filter.mp el
    refine conflict_small tr o u (ut e) (va.trans sub) v (hd l e) ?_
    intro Y yb nn
    exact all _ yb nn (by
      rw [d.1]
      have a := tr.pivot _ ek
      exact (hs _ (mem_insert_self ..)).2 _ a.1 a.2)
  have h₁ := sum_le_sum high
  have e : ∑ l ∈ W, (V.filter (G l)).card = ∑ j ∈ V, (W.filter fun l => G l j).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G
  rw [sum_const,smul_eq_mul,←mul_sum,←e] at h₁
  have h₂ := sum_le_sum low
  rw [←mul_sum,sum_const,smul_eq_mul] at h₂
  have val : 32*C*(f+1)*g^2 ≤ 16*C*(f+1)*g^2 := by
    calc
      _ = ample C f*(2*g*g) := by unfold ample;ring
      _ ≤ ample C f*(C*∑ l ∈ W, (V.filter (G l)).card) :=
        Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ n).trans h₁)
      _ = C*(ample C f*∑ l ∈ W, (V.filter (G l)).card) := mul_left_comm ..
      _ ≤ C*(2*(m+g)*(8*g)) := Nat.mul_le_mul_left _ (h₂.trans (Nat.mul_le_mul_right _ s))
      _ = _ := by rw [mg]; ring
  have p : 0 < 16*C*(f+1)*g^2 := by positivity
  linarith

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.unloaded
