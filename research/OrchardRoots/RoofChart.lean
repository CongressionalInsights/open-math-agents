import RoofStrip
import LocalViews

/-!
# Turning every separator back into a reference point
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

def ray (h : ℝ) (p : ℝ²) : Ray :=
  (coord h (chart p),(chart p).2)

def anchor (h : ℝ) (a : Ray) : ℝ² := chart.symm (a.1-h*a.2,a.2)

def height (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²) (l : Line) :=
  val h (v l) (chart (y l))

lemma read_ray (h : ℝ) (p : ℝ²) (t : ℝ) : read (ray h p) t = val h t (chart p) := rfl

lemma ray_back (h : ℝ) (a : Ray) : ray h (anchor h a) = a := by
  simp only [ray,anchor,chart.apply_symm_apply,coord,sub_add_cancel]

lemma ray_inj (u : Good S h) : Set.InjOn (fun p => (ray h p).1) ↑S :=
  fun _ i _ j e => u.injective i j e

lemma ray_cap (cap : NonCollinearFor 5 (S : Set ℝ²)) (h : ℝ) :
    Roof.incident S (ray h) := by
  intro t w
  refine (card_le_card ?_).trans (Zone.relative_cap cap one_ne_zero (0:ℝ²) h t
    (w-val h t (chart 0)))
  intro p ep
  obtain ⟨i,q⟩ := mem_filter.mp ep
  rw [read_ray] at q
  exact mem_filter.mpr ⟨i,by rw [Zone.relative_value,one_mul,q]⟩

lemma toward {w : ℝ²} (le : Belt.dist (seen h S p s) (seen h S q t) ≤ d)
    (left : val h s (chart p) < val h s (chart w))
    (right : val h t (chart w) ≤ val h t (chart q)) :
    ∃ τ, Belt.dist (seen h S p s) (seen h S w τ) ≤ d := by
  let f := relative h 1 0
  let b := along h 0 p s
  let c := along h 0 q t
  have l : b 1 < f.value w (b 0) := by
    change f.value p s < f.value w s
    simp only [f,Zone.relative_value,one_mul,sub_lt_sub_iff_right,left]
  have r : f.value w (c 0) ≤ c 1 := by
    change f.value w t ≤ f.value q t
    simp only [f,Zone.relative_value,one_mul,sub_le_sub_iff_right,right]
  obtain ⟨u,z,g⟩ := cross f w l r
  have same : paint f S u = seen h S w (u 0) := by
    rw [←along_paint h 0]
    change Belt.region f S (u 0) (u 1) = _
    rw [←g]
    rfl
  refine ⟨u 0,?_⟩
  rw [←along_paint h 0 S p s,←along_paint h 0 S q t] at le
  rw [←same,←along_paint h 0 S p s,Belt.flip]
  exact (card_le_card (Belt.between z)).trans le

lemma toward_weak {w : ℝ²} (le : Belt.dist (seen h S p s) (seen h S q t) ≤ d)
    (left : val h s (chart p) ≤ val h s (chart w))
    (right : val h t (chart w) ≤ val h t (chart q)) :
    ∃ τ, Belt.dist (seen h S p s) (seen h S w τ) ≤ d := by
  rcases left.eq_or_lt with e|e
  · refine ⟨s,?_⟩
    unfold Belt.dist
    rw [show (fun a b : ℝ² => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq ℝ²) from Subsingleton.elim ..]
    simp [seen,e]
  exact toward le e right

lemma separated (u : (l,k) ∈ neighbors S T h v y d)
    (test : Sep Z (v l) (height h v y l) (v k) (height h v y k)) :
    ∃ a ∈ Z, l ∈ sight S T h v y (anchor h a) d ∨ k ∈ sight S T h v y (anchor h a) d := by
  obtain ⟨e,b⟩ := mem_filter.mp u
  obtain ⟨i,j⟩ := mem_product.mp e
  obtain ⟨a,z,g⟩ := test
  have eq (t) : read a t = val h t (chart (anchor h a)) :=
    (congrArg (fun r => read r t) (ray_back h a)).symm
  rw [eq,eq] at g
  refine ⟨a,z,?_⟩
  rcases g with ⟨e,f⟩|⟨e,f⟩
  · exact Or.inr (mem_filter.mpr ⟨j,toward_weak ((Belt.flip ..).le.trans b) f e⟩)
  exact Or.inl (mem_filter.mpr ⟨i,toward_weak b e f⟩)

end
end OrchardRoots.Flow

#print axioms OrchardRoots.Flow.ray_cap
#print axioms OrchardRoots.Flow.toward
#print axioms OrchardRoots.Flow.separated
