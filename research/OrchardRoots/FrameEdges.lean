import FrameVertices

/-!
# The six different supporting lines and their incidence with vertices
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
open Shore (failing confined)
open Spacing (join)
open OrchardRoots.Flow (visible)
variable {w : ℕ}

def slots := (univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1 < p.2

lemma slots_count : slots.card = 6 := by decide

lemma Edge.sorted (a : Edge f u t) : ∃ i j, i < j ∧ On f u i j t := by
  obtain ⟨i,j,n,k⟩ := a
  rcases n.lt_or_gt with b|b
  · exact ⟨i,j,b,k⟩
  exact ⟨j,i,b,k.rev⟩

lemma match_edge (g : Roles S G f) (lt : t ∈ G) (ks : s ∈ G) (ij : i ≠ j)
    (x : On f u i j t) (z : On f u i j s) : t = s :=
  g.unique t lt s ks i j ij (x.1.trans z.1.symm) (x.2.trans z.2.symm)

lemma Tested.six (a : Tested S G f h v y r P u) (g : Roles S G f) :
    (edges G f u).card = 6 := by
  choose e t z using every_edge a.1
  rw [←slots_count,eq_comm]
  apply card_bij (fun p _ => e p.1 p.2)
  · intro p i
    exact mem_filter.mpr ⟨t _ _,_,_,(show p.1 < p.2 from (mem_filter.mp i).2).ne,z _ _⟩
  · rintro ⟨i,j⟩ x ⟨b,c⟩ y n
    change e i j = e b c at n
    have w := z b c
    rw [←n] at w
    have o := a.same g (t i j) (mem_filter.mp x).2 (mem_filter.mp y).2 (z i j) w
    exact Prod.ext o.1 o.2
  intro s i
  obtain ⟨m,w⟩ := mem_filter.mp i
  obtain ⟨i,j,ij,x⟩ := w.sorted
  exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ij⟩,match_edge g (t _ _) m ij.ne (z i j) x⟩

def hitsOf (S : Finset ℝ²) (t : Line) := S.filter fun p => p ∈ t

def extras (S : Finset ℝ²) (f : Line → Fin 4 → ℝ²) (u : Line × Line) (t : Line) :=
  hitsOf S t \ vertices f u

lemma Tested.edge_vertices (a : Tested S G f h v y r P u) (g : Roles S G f)
    (lt : t ∈ G) (ij : i ≠ j) (x : On f u i j t) :
    hitsOf S t ∩ vertices f u = {read f u i,read f u j} := by
  ext p
  constructor
  · intro e
    obtain ⟨w,k⟩ := mem_inter.mp e
    obtain ⟨b,_,rfl⟩ := mem_image.mp k
    rcases a.only g lt ij x (mem_filter.mp w).2 with rfl|rfl <;> simp
  intro e
  simp only [mem_insert,mem_singleton] at e
  rcases e with rfl|rfl
  · exact mem_inter.mpr ⟨mem_filter.mpr (x.line g lt),mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  exact mem_inter.mpr ⟨mem_filter.mpr (x.rev.line g lt),mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩

lemma Tested.extra_count (a : Tested S G f h v y r P u) (g : Roles S G f)
    (e : t ∈ edges G f u) : (extras S f u t).card = 2 := by
  obtain ⟨lt,i,j,ij,x⟩ := mem_filter.mp e
  have q := card_sdiff_add_card_inter (hitsOf S t) (vertices f u)
  rw [a.edge_vertices g lt ij x,card_pair ((a.injective g).ne ij),
    show (hitsOf S t).card = 4 from four_points (g.physical _ lt)] at q
  unfold extras
  omega

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.slots_count
#print axioms OrchardRoots.Frame.Tested.six
#print axioms OrchardRoots.Frame.Tested.edge_vertices
#print axioms OrchardRoots.Frame.Tested.extra_count
