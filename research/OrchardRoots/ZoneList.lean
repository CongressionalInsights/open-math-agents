import ShallowCatalog

/-!
# Listing all possible physical lines from a recovered set of points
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


def joins (Y : Finset ℝ²) : Finset Line :=
  (Y ×ˢ Y).image fun e => line[ℝ,e.1,e.2]

def bank (F : Tests (Fin r)) (L : ℕ) (𝓕 : Finset (Finset ℝ²)) :=
  𝓕.biUnion fun P => joins (run F L P)

def bankRate (F : Tests (Fin r)) (L m : ℕ) :=
  80000*28*((cost F)^[L] (Belt.listCap (26*m)))^2

lemma bank_size (lib : Library Q h a d m 𝓕) (F : Tests (Fin r)) (L : ℕ)
    (md : m ≤ d) (dp : 0 < d) :
    (bank F L 𝓕).card ≤ bankRate F L m*(Q.card+1)*d := by
  let K := (cost F)^[L] (Belt.listCap (26*m))
  have one (P) (e : P ∈ 𝓕) : (joins (run F L P)).card ≤ K^2 := by
    refine card_image_le.trans ?_
    rw [card_product,←sq]
    exact Nat.pow_le_pow_left (run_cost F L (lib.2.1 _ e)) 2
  refine (card_biUnion_le_card_mul _ _ _ one).trans
    ((Nat.mul_le_mul_right _ lib.1).trans ?_)
  have d' : 26*m+d+1 ≤ 28*d := by omega
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (80000*(Q.card+1)) d')).trans_eq ?_
  unfold bankRate K
  ring

lemma half_inside (e : X ⊆ B) (sub : X ⊆ Y ∪ Z) (big : 8 ≤ n)
    (sz : n ≤ X.card+2) (lo : B.card ≤ R*n) :
    B.card ≤ 4*R*(Y ∩ B).card ∨ B.card ≤ 4*R*(Z ∩ B).card := by
  have inc : X ⊆ (Y ∩ B) ∪ (Z ∩ B) := by
    rw [←union_inter_distrib_right]
    exact subset_inter sub e
  have cost := (card_le_card inc).trans (card_union_le ..)
  rcases le_total (Y ∩ B).card (Z ∩ B).card with a|a
  · exact Or.inr (lo.trans ((Nat.mul_le_mul_left R
      (show n ≤ 4*(Z ∩ B).card by omega)).trans_eq (by ring)))
  exact Or.inl (lo.trans ((Nat.mul_le_mul_left R
    (show n ≤ 4*(Y ∩ B).card by omega)).trans_eq (by ring)))

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.bank_size
#print axioms OrchardRoots.Broad.half_inside
