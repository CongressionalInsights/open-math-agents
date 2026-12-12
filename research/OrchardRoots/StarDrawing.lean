import SimpleJumps

/-!
# Contract the surviving jumps to a simple planar graph
-/

namespace OrchardRoots.Shore
open Finset
open scoped Classical
noncomputable section

open scoped EuclideanGeometry symmDiff
open Zone (Good relative relative_value)
open Belt (dist triangle paint spot)
open Broad (along along_paint seen)
open OrchardRoots.Flow (visible)
open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
variable {V : Finset Cell} {S X Y Z W : Cell} {p q a z : ℝ²}
  {h s t u v w : ℝ} {d k m n r : ℕ} {B : Cell → Set ℝ²}
  {f : Cell → ℝ² → ℝ}
variable {E F : Finset Jump} {e i j : Jump} {A : Finset Cell}

def table (S : Cell) (V : Finset Cell) (B : Cell → Set ℝ²) (h : ℝ)
    (f : Cell → ℝ² → ℝ) : Sheet Cell ℝ² Jump where
  sites := V
  pens := S
  edges := jumps S V B h f
  ends := Jump.ends
  pen := Jump.pen
  ink := ink
  clashes := clashing S h f (jumps S V B h f)
  cuts := crossed h f (jumps S V B h f)

lemma Arrayed.planar (o : Arrayed S h V d B f) (g : Good S h) :
    (table S V B h f).Costed := by
  intro A sub E et both tags clear
  have ends (e : E) : e.val.ends ⊆ A := both _ e.property
  have valid (e : E) : Step S V B h f e.val := jumping.mp (et e.property)
  have comp (i j : E) : Compatible S h f i.val j.val := by
    refine ⟨tags i.val i.property j.val j.property,?_,?_⟩
    · exact fun q => (clear _ i.property _ j.property).1
        (mem_filter.mpr ⟨mem_product.mpr ⟨et i.property,et j.property⟩,q⟩)
    exact fun q => (clear _ j.property _ i.property).1
      (mem_filter.mpr ⟨mem_product.mpr ⟨et j.property,et i.property⟩,q⟩)
  let s := fun e : E => (⟨e.val.src,ends e e.val.at_src⟩ : A)
  let t := fun e : E => (⟨e.val.dst,ends e e.val.at_dst⟩ : A)
  let P := fun x : A => B x.val
  let L := fun e : E => e.val.start f h
  let R := fun e : E => e.val.finish f h
  have diff (e : E) : s e ≠ t e := fun q => (valid e).diff (congrArg Subtype.val q)
  have simple : Function.Injective (fun e : E => ({s e,t e} : Finset A)) := by
    intro i j q
    have z := congrArg (Finset.image (fun p : A => p.val)) q
    simp only [image_insert,image_singleton] at z
    exact Subtype.ext (o.simple g (valid i) (valid j) (comp i j) z)
  have structure₀ (x : A) : (P x).Nonempty ∧ IsCompact (P x) ∧ IsPreconnected (P x) :=
    let w := o.star _ (sub x.property)
    ⟨w.inhabited,w.closed,w.one⟩
  have dis (x y : A) (q : x ≠ y) : Disjoint (P x) (P y) :=
    o.disjoint (sub x.property) (sub y.property) (fun e => q (Subtype.ext e))
  have safe (e : E) (x : A) (l : s e ≠ x) (r : t e ≠ x) :
      Disjoint (P x) (segment ℝ (L e) (R e)) := by
    apply Set.disjoint_left.mpr
    intro z a b
    have j := o.safe (valid e) (sub x.property) a b
    rcases mem_insert.mp j with k|k
    · exact l (Subtype.ext k.symm)
    exact r (Subtype.ext (mem_singleton.mp k).symm)
  have no (i j : E) (q : i ≠ j) :
      Disjoint (segment ℝ (L i) (R i)) (segment ℝ (L j) (R j)) := by
    refine o.disjoint_edges (valid i) (valid j) (fun e => q (Subtype.ext e)) (comp i j) ?_
    exact fun w => (clear _ i.property _ j.property).2
      (mem_filter.mpr ⟨mem_product.mpr ⟨et i.property,et j.property⟩,w⟩)
  simpa using Reach.segment_bound diff simple structure₀ dis
    (show ∀ e, L e ∈ P (s e) from fun e => o.start (valid e))
    (show ∀ e, R e ∈ P (t e) from fun e => o.finish (valid e))
    safe (fun i j q _ l r => False.elim ((Set.disjoint_left.mp (no i j q)) l r))

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.Arrayed.planar
