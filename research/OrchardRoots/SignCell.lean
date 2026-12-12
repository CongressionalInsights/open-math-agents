import RoofChart

/-!
# One open cell cut out by the wires outside the pool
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

def high (S B X : Finset ℝ²) (h : ℝ) := ((S \ B) ∩ X).image (ray h)

def low (S B X : Finset ℝ²) (h : ℝ) := ((S \ B) \ X).image (ray h)

def Cell (S B X : Finset ℝ²) (h t w : ℝ) :=
  under (high S B X h) t w ∧ Over (low S B X h) t w

lemma signs (ep : p ∈ S) (np : p ∉ B) :
    p ∈ X → ray h p ∈ high S B X h :=
  fun a => mem_image_of_mem _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨ep,np⟩,a⟩)

lemma negative (ep : p ∈ S) (np : p ∉ B) :
    p ∉ X → ray h p ∈ low S B X h :=
  fun a => mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ep,np⟩,a⟩)

lemma Cell.same (inC : Cell S B X h s (val h s (chart a))) (ep : p ∈ S) (np : p ∉ B) :
    p ∈ seen h S a s ↔ p ∈ X := by
  constructor
  · intro i
    by_contra n
    exact ((inC.2 _ (negative ep np n)).not_gt (mem_filter.mp i).2)
  exact fun i => mem_filter.mpr ⟨ep,inC.1 _ (signs ep np i)⟩

lemma Cell.short (inC : Cell S B X h s (val h s (chart a)))
    (inD : Cell S B X h t (val h t (chart q))) (bs : B ⊆ S) :
    Belt.dist (seen h S a s) (seen h S q t) = Belt.dist (seen h B a s) (seen h B q t) ∧
    Belt.dist (seen h S a s) (seen h S q t) ≤ B.card := by
  have img : seen h S a s ∆ seen h S q t ⊆ B := by
    intro p e
    by_contra n
    rcases mem_symmDiff.mp e with ⟨i,j⟩|⟨i,j⟩
    · have k := (mem_filter.mp i).1
      exact j ((inD.same k n).mpr ((inC.same k n).mp i))
    have k := (mem_filter.mp i).1
    exact j ((inC.same k n).mpr ((inD.same k n).mp i))
  have eq : seen h S a s ∆ seen h S q t = seen h B a s ∆ seen h B q t := by
    ext p
    by_cases u : p ∈ B
    · simp only [mem_symmDiff,seen,mem_filter,bs u,u,true_and]
    exact iff_of_false (fun z => u (img z))
      (fun z => (mem_symmDiff.mp z).elim (fun h => u (mem_filter.mp h.1).1)
        (fun h => u (mem_filter.mp h.1).1))
  unfold Belt.dist
  rw [show (fun a b : ℝ² => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq ℝ²) from Subsingleton.elim ..]
  exact ⟨congrArg card eq,card_le_card img⟩

lemma inside (o : Ordered S T h v) (mark : Marked S T y) (i : k ∈ view S T h v y d l) :
    Cell S (pool S h v y d l) (code S h v y l) h (v k) (height h v y k) := by
  obtain ⟨_,keep,_⟩ := localized o mark i
  constructor
  · intro r er
    obtain ⟨p,b,rfl⟩ := mem_image.mp er
    obtain ⟨u,x⟩ := mem_inter.mp b
    obtain ⟨_,z⟩ := mem_sdiff.mp u
    have next' : p ∈ code S h v y k := by
      by_contra n
      exact z (keep (mem_symmDiff.mpr (.inl ⟨x,n⟩)))
    exact (mem_filter.mp next').2
  intro r er
  obtain ⟨p,b,rfl⟩ := mem_image.mp er
  obtain ⟨u,x⟩ := mem_sdiff.mp b
  obtain ⟨pS,z⟩ := mem_sdiff.mp u
  rcases lt_trichotomy (read (ray h p) (v k)) (height h v y k) with q|q|q
  · exact q
  · have g : code S h v y k = seen h S p (v k) := by
      change val h (v k) (chart p) = val h (v k) (chart (y k)) at q
      unfold code seen
      rw [q]
    exact (z (mem_filter.mpr ⟨pS,v k,g ▸ (mem_filter.mp i).2⟩)).elim
  exact (z (keep (mem_symmDiff.mpr (.inr ⟨mem_filter.mpr ⟨pS,q⟩,x⟩)))).elim

end
end OrchardRoots.Flow

#print axioms OrchardRoots.Flow.Cell.short
#print axioms OrchardRoots.Flow.inside
