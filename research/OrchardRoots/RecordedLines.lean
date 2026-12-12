import WindowSquares
import OriginalVisibility

/-!
# Four original roles and a common support for the six lines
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

structure Roles (S : Finset ℝ²) (T : Finset Line) (f : Line → Fin 4 → ℝ²) : Prop where
  physical : ∀ l ∈ T, l ∈ four S
  mark : ∀ l ∈ T, ∀ i, f l i ∈ S ∧ f l i ∈ l
  different : ∀ l ∈ T, Function.Injective (f l)

lemma Roles.restrict (g : Roles S T f) (u : U ⊆ T) : Roles S U f :=
  ⟨fun _ i => g.physical _ (u i),fun _ i => g.mark _ (u i),fun _ i => g.different _ (u i)⟩

lemma Roles.unique (g : Roles S T f) : Unique T f := by
  intro l i k j a b n p q
  have ne := (g.different l i).ne n
  have h := line_through (g.physical l i) (g.mark l i a).2 (g.mark l i b).2 ne
  rw [p,q] at h
  exact h.symm.trans (line_through (g.physical k j) (g.mark k j a).2
    (g.mark k j b).2 ((g.different k j).ne n))

def Locale (S : Finset ℝ²) (T G : Finset Line) (W : Finset ℝ²) (h : ℝ)
    (v : Line → ℝ) (y : Line → ℝ²) (d H : ℕ) :=
  G ⊆ T ∧ W ⊆ S ∧ W.card ≤ H*d ∧ supports S W G ∧
    ∀ l ∈ G, ∀ k ∈ G, dist (code S h v y l) (code S h v y k) ≤ 2*d

def Reading (W : Finset ℝ²) (J M : ℕ) (D : Tests (Fin (length M))) :=
  ∀ A ⊆ W, W.card ≤ J*A.card → W ⊆ Broad.run D M A ∧
    (Broad.run D M A).card ≤ (Gap.cost D)^[M] A.card

lemma localize (e : Spacing.Sample S T h v y d r H J M D l) :
    ∃ G W, Locale S T G W h v y d H ∧ d^2 ≤ 2*H*G.card ∧ Reading W J M D := by
  obtain ⟨W,s,b,G,g,m,a,_,w⟩ := e
  have v' : G ⊆ view S T h v y d l := g.trans (filter_subset ..)
  refine ⟨G,W,⟨v'.trans (filter_subset ..),s,b,fun k i => a k (mem_insert_of_mem i),?_⟩,m,w⟩
  intro j i k e
  have ij := (mem_filter.mp (v' i)).2
  have ik := (mem_filter.mp (v' e)).2
  rw [Belt.flip] at ij
  exact (triangle _ _ _).trans ((Nat.add_le_add ij ik).trans_eq (two_mul d).symm)

def Ready (S : Finset ℝ²) (T : Finset Line) (f : Line → Fin 4 → ℝ²)
    (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²)
    (d H L J M : ℕ) (D : Tests (Fin (length M))) (E F : Finset (Line × Line)) (l : Line) :=
  ∃ G W, Locale S T G W h v y d H ∧ Reading W J M D ∧ l ∈ G ∧
    d^2 ≤ L*(G.filter fun k => (l,k) ∈ kept G f E F).card

def Short (T : Finset Line) (E : Finset (Line × Line)) (L n : ℕ) (l : Line) :=
  L*(T.filter fun s => (l,s) ∈ E).card ≤ n

lemma Short.less (a : Short T E L n l) (u : U ⊆ T) : Short U E L n l :=
  (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ u))).trans a

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.Roles.unique
#print axioms OrchardRoots.Frame.localize
#print axioms OrchardRoots.Frame.Short.less
