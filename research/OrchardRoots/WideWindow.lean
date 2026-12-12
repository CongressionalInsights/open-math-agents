import UnpaidGroups

/-!
# Counting a fixed small group against a window of arbitrary larger width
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

def crowded (S : Finset ℝ²) (E : ℝ² → Finset ℝ²) (T U : Finset Line)
    (v : Line → ℝ) (y : Line → ℝ²) (g C : ℕ) (Z : Finset (Line × Line)) (j : Line) :=
  g ≤ C*(U.filter fun l => Unpaid S E T v y g Z l j).card

lemma bracket (w : Earlier T v y m (2*b) k j) (e : Conflict S E T v y g l j) :
    Close y (index T v y) (m+g) l k := by
  obtain ⟨a,b,c⟩ := w
  obtain ⟨⟨d,r,s⟩,_⟩ := e
  exact ⟨d.symm.trans a,by omega,by omega⟩

lemma isolated (cap : NonCollinearFor 5 (S : Set ℝ²))
    (at' : Atlas S h E (C*m+4) (C*(m+g)+4) I) (es : ∀ a ∈ S, E a ⊆ S)
    (tr : Trio S T y x z) (o : Ordered S T h v)
    (u : Good S h) (ut : U ⊆ T) (hd : ∀ l ∈ U, Light S T h v y C (m+g) l)
    (sub : A₀ ⊆ T) (ek : k ∈ T) (kl : Light S T h v y C m k)
    (heavy : ∀ j ∈ A₀, crowded S E T U v y g C (tickets F R I S) j)
    (cp : 0 < C) (bp : 0 < b) (bg : b ≤ g) (mg : m = f*b) :
    ¬Robust S T A₀ v y m b (ample C f) R F k := by
  rintro ⟨V,va,n,prev,B,_,_,hs,all⟩
  have gp := bp.trans_le bg
  obtain ⟨τ,en⟩ := common_interval tr (va.trans sub) (card_pos.mp ((by positivity : 0 < 2*b).trans_le n)) bp prev
  let G := Unpaid S E T v y g (tickets F R I S)
  let W := U.filter fun l => Close y (index T v y) (m+g) l k
  have s : W.card ≤ 2*(m+g) := nearby (unique tr o Subset.rfl) ut _ _
  have v : supports S B V := fun j a => hs _ (mem_insert_of_mem a)
  have high (j) (ej : j ∈ V) : g ≤ C*(W.filter fun l => G l j).card := by
    refine (heavy j (va ej)).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro l e
    obtain ⟨a,c⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,bracket (prev j ej) c.1⟩,c⟩
  have low (l) (el : l ∈ W) : ample C f * (V.filter (G l)).card ≤ 8*b := by
    obtain ⟨e,d⟩ := mem_filter.mp el
    refine group_unpaid cap u tr o at' (va.trans sub) (ut e) es en kl (hd l e) v ?_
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
  have val : 32*C*(f+1)*b*g ≤ 16*C*(f+1)*b*g := by
    calc
      _ = ample C f*(2*b*g) := by unfold ample;ring
      _ ≤ ample C f*(C*∑ l ∈ W, (V.filter (G l)).card) :=
        Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ n).trans h₁)
      _ = C*(ample C f*∑ l ∈ W, (V.filter (G l)).card) := mul_left_comm ..
      _ ≤ C*(2*(m+g)*(8*b)) := Nat.mul_le_mul_left _ (h₂.trans (Nat.mul_le_mul_right _ s))
      _ ≤ C*(2*(f*g+g)*(8*b)) := by rw [mg]; gcongr
      _ = _ := by ring
  have p : 0 < 16*C*(f+1)*b*g := by positivity
  linarith

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.isolated
