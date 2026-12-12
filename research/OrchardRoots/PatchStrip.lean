import CellLines

/-!
# Keeping the true joins under the signs of the ambient sample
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

open Broad (along along_paint)
open Zone (Wires)
open Belt (paint region spot)
variable {b c u₀ : ℝ²}
open Roof (Ray read Sep under Over)
variable {a₀ : Ray} {O R Z : Finset Ray} {N : ℕ}
variable {D b I : ℕ}

def guardSize (J : ℕ) := 2*Roof.number (64*J)

def Admits (B : Finset ℝ²) (E : ℝ² → Finset ℝ²)
    (l k : Line) :=
  ∀ p ∈ B, p ∈ l → ∀ q ∈ B, q ∈ k → p ≠ q ∧ q ∉ E p

def away (B : Finset ℝ²) (T : Finset Line) (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²)
    (d : ℕ) (Z : Finset Ray) :=
  T \ Z.biUnion fun a => sight B T h v y (anchor h a) d

lemma guardBudget (B : Finset ℝ²) (e : ∀ p, (E p).card ≤ 32*m)
    (h : 32*J*m ≤ B.card) :
    J*budget E B ≤ B.card^2 := by
  have q := sum_le_sum (s := B) (fun p _ => e p)
  rw [sum_const,smul_eq_mul] at q
  refine (Nat.mul_le_mul_left _ q).trans ?_
  calc
    _ = B.card*(32*J*m) := by ring
    _ ≤ B.card*B.card := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem guards (g : Patch S B T X h v y)
    (cap : NonCollinearFor 5 (B : Set ℝ²)) (u : Good B h)
    (o : Ordered B T h v) (mark : Marked B T y) (jp : 0 < J)
    (big : 32*J ≤ B.card) (d : ℕ) :
    ∃ (Z : Finset Ray) (E : ℝ² → Finset ℝ²), Z.card ≤ guardSize J ∧
      (∀ p ∈ B, E p ⊆ B) ∧ J*budget E B ≤ B.card^2 ∧
      ∀ (l k : Line), (l,k) ∈ neighbors B (away B T h v y d Z) h v y d →
        Admits B E l k → k ∈ partners S T h v y d B.card l := by
  let m := B.card/(32*J)
  have mp : 0 < m := Nat.div_pos big (by positivity)
  have sz : B.card ≤ 64*J*m := by
    have z : B.card < 32*J*(m+1) := Nat.lt_mul_div_succ _ (by positivity)
    calc
      _ ≤ 32*J*(m+1) := z.le
      _ ≤ 32*J*(2*m) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  obtain ⟨Z,E,n,e,w⟩ := Roof.strip (ray_cap cap h) (ray_inj u)
    (x := v) (y := height h v y) (T := T) (O := high S B X h) (R := low S B X h)
    (fun l i => (g.fixed l i).1) (fun l i => (g.fixed l i).2) mp sz
  have b := guardBudget B (fun p => (e p).2) (show 32*J*m ≤ B.card from Nat.mul_div_le ..)
  refine ⟨Z,E,n,fun p _ => (e p).1,b,?_⟩
  intro l k close clear
  obtain ⟨i,le⟩ := mem_filter.mp close
  obtain ⟨l',k'⟩ := mem_product.mp i
  obtain ⟨hl,out⟩ := mem_sdiff.mp l'
  obtain ⟨hk,avoid⟩ := mem_sdiff.mp k'
  have test : ¬ Sep Z (v l) (height h v y l) (v k) (height h v y k) := by
    intro t
    obtain ⟨a,z,c⟩ := separated (show (l,k) ∈ neighbors B T h v y d from
      mem_filter.mpr ⟨mem_product.mpr ⟨hl,hk⟩,le⟩) t
    exact c.elim (fun e => out (mem_biUnion.mpr ⟨a,z,e⟩))
      (fun e => avoid (mem_biUnion.mpr ⟨a,z,e⟩))
  apply g.cross_pair le hl hk
  intro p ep a q eq c
  obtain ⟨ne,no⟩ := clear p ep a q eq c
  exact ⟨ne,w l hl k hk test p ep (o _ hl _ ep a _ (mark _ hl).1 (mark _ hl).2)
    q eq (o _ hk _ eq c _ (mark _ hk).1 (mark _ hk).2) ne no⟩

end
end OrchardRoots.Flow

#print axioms OrchardRoots.Flow.guardBudget
#print axioms OrchardRoots.Flow.guards
