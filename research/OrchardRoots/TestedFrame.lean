import OppositeTax

/-!
# Checks on every opposite and adjacent pair of the six lines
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

def Tested (S : Finset ℝ²) (G : Finset Line) (f : Line → Fin 4 → ℝ²)
    (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²) (r : ℕ) (P : Finset (ℝ² × ℝ²)) (u : Line × Line) :=
  u ∈ squares G f ∧ ∀ p : Order4, Function.Surjective p → ∀ e ∈ G ×ˢ G,
    (Records f p u e → Opposite S h v y r P e.1 e.2) ∧
    (Adjacent f p u e → Next S f P (p 0) e.1 e.2)

lemma tested (g : Good S h) (ord : Ordered S T h v) (m : Marked S T y)
    (roles : Roles S T f) (loc : Locale S T G W h v y d H)
    (k : u ∈ kept G f (blocked S T h v y d r P) (forbidden S T v f d P)) :
    Tested S G f h v y r P u := by
  obtain ⟨z,a⟩ := mem_filter.mp k
  refine ⟨z,?_⟩
  intro p b e j
  obtain ⟨x,w⟩ := mem_product.mp j
  have near := loc.2.2.2.2 _ x _ w
  have t := a p b e j
  exact ⟨fun q => clear g ord m roles.physical (loc.1 x) (loc.1 w) near (t.1 q),
    fun q => unblocked roles g ord m (loc.1 x) (loc.1 w) (q.2.1.trans q.1.1.symm)
      near (t.2 q)⟩

def Center (S : Finset ℝ²) (T : Finset Line) (f : Line → Fin 4 → ℝ²)
    (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²)
    (d H L J M : ℕ) (D : Tests (Fin (length M))) (r : ℕ) (P : Finset (ℝ² × ℝ²)) (l : Line) :=
  ∃ G W, Locale S T G W h v y d H ∧ Reading W J M D ∧ l ∈ G ∧
    d^2 ≤ L*(G.filter fun k => Tested S G f h v y r P (l,k)).card

lemma center (g : Good S h) (ord : Ordered S T h v) (m : Marked S T y)
    (roles : Roles S T f)
    (a : Ready S T f h v y d H L J M D (blocked S T h v y d r P)
      (forbidden S T v f d P) l) : Center S T f h v y d H L J M D r P l := by
  obtain ⟨G,W,loc,x,j,e⟩ := a
  exact ⟨G,W,loc,x,j,e.trans (Nat.mul_le_mul_left _ (card_le_card fun _ i =>
    mem_filter.mpr ⟨(mem_filter.mp i).1,tested g ord m roles loc (mem_filter.mp i).2⟩))⟩

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.tested
#print axioms OrchardRoots.Frame.center
