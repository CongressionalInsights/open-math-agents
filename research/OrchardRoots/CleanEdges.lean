import ManyTested

/-!
# Exclusions on distinct marks of the same supporting line
-/

namespace OrchardRoots.Frame
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Zone (Good)
open History (Ordered Marked)
open OrchardRoots.Flow (code view partners)
open Belt (dist triangle)
open Track (supports)
open Shift (Tests)
open Recover (length)
open scoped EuclideanGeometry symmDiff

variable {S A B W : Finset ℝ²} {T U V G I : Finset Line} {l k j : Line}
    {h : ℝ} {v : Line → ℝ} {y : Line → ℝ²} {f : Line → Fin 4 → ℝ²}
    {E F : Finset (Line × Line)} {H K L J M C d r N m n : ℕ}
    {D : Tests (Fin (length M))}
open History (position Trio)
open Broad (Conflict collisions)
open Gap (Earlier index)
open Glass (rows)
open OrchardRoots.Flow (neighbors affected)
open Spacing (Distinct Spread)
variable {a p q : ℝ²} {i j b : Fin 4} {P Z : Finset (ℝ² × ℝ²)} {L₀ : ℕ}
variable {u e : Line × Line} {t s : Line} {o : Order4} {c b' : Fin 4} {Q R : ℕ}

def shadow (P : Finset (ℝ² × ℝ²)) : Finset Line :=
  P.image fun e => line[ℝ,e.1,e.2]

lemma clean_line (sub : ∀ l ∈ T, l ∈ four S) (f : l ∈ T \ shadow P)
    (pl : p ∈ l) (ql : q ∈ l) (n : p ≠ q) : (p,q) ∉ P := by
  obtain ⟨i,b⟩ := mem_sdiff.mp f
  exact fun k => b (mem_image.mpr ⟨(p,q),k,line_through (sub _ i) pl ql n⟩)

def Clean (S : Finset ℝ²) (G : Finset Line) (P : Finset (ℝ² × ℝ²)) :=
  ∀ l ∈ G, ∀ p ∈ S, p ∈ l → ∀ q ∈ S, q ∈ l → p ≠ q → (p,q) ∉ P

def Stock (S : Finset ℝ²) (T : Finset Line) (f : Line → Fin 4 → ℝ²)
    (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²)
    (d H L J M : ℕ) (D : Tests (Fin (length M))) (r : ℕ) (P : Finset (ℝ² × ℝ²)) (l : Line) :=
  ∃ G W, Locale S T G W h v y d H ∧ Reading W J M D ∧ l ∈ G ∧ Clean S G P ∧
    d^2 ≤ L*(G.filter fun k => Tested S G f h v y r P (l,k)).card

lemma stock (roles : Roles S T f)
    (a : Center S (T \ shadow P) f h v y d H L J M D r P l) :
    Stock S T f h v y d H L J M D r P l := by
  obtain ⟨G,W,loc,x,j,e⟩ := a
  exact ⟨G,W,loc.more sdiff_subset,x,j,fun _ i _ _ z _ _ k =>
    clean_line roles.physical (loc.1 i) z k,e⟩

lemma stock_loss (roles : Roles S T f) :
    (T.filter fun l => ¬ Stock S T f h v y d H L J M D r P l).card ≤ P.card +
      ((T \ shadow P).filter fun l => ¬ Center S (T \ shadow P) f h v y d H L J M D r P l).card := by
  refine le_trans ?_ (Nat.add_le_add_right (show (shadow P).card ≤ P.card from card_image_le) _)
  refine le_trans (card_le_card ?_) (card_union_le ..)
  intro l i
  by_cases e : l ∈ shadow P
  · exact mem_union_left _ e
  obtain ⟨j,a⟩ := mem_filter.mp i
  exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨j,e⟩,fun q => a (stock roles q)⟩)

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.clean_line
#print axioms OrchardRoots.Frame.stock
#print axioms OrchardRoots.Frame.stock_loss
