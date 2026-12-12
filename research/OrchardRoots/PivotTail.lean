import StrongCell
import LastRanks

/-!
# A full set of earlier marks common to one target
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


lemma tail (tr : Trio S T y x z) (o : Ordered S T h v) (P : Partition S T v m y)
    (sv : V ⊆ T) (big : 4*g ≤ V.card)
    (same : ∀ l ∈ V, ∀ k ∈ V, P.key l = P.key k) (gp : 0 < g) :
    ∃ l ∈ V, ∃ W ⊆ V, 2*g ≤ W.card ∧ ∀ j ∈ W, Earlier T v y m (2*g) l j := by
  obtain ⟨l,el,best⟩ := exists_max_image V (index T v y) (card_pos.mp (by omega))
  let b := Gap.band T V v y (2*g) l
  have bb : b.card ≤ 2*g := Gap.band_size tr o P sv same el _
  refine ⟨l,el,V \ b,sdiff_subset,?_,?_⟩
  · have sz := card_sdiff_add_card_eq_card (show b ⊆ V from filter_subset ..)
    omega
  intro j ej
  obtain ⟨a,c⟩ := mem_sdiff.mp ej
  have gap : index T v y j + 2*g ≤ index T v y l :=
    le_of_not_gt (fun lt => c (mem_filter.mpr ⟨a,lt,best j a⟩))
  have ne : j ≠ l := by rintro rfl;omega
  have near := Gap.near_rank (Window.class_near tr o P (sv el) (sv a) (same _ el _ a) ne)
  exact ⟨near.1,gap,near.2.2⟩

def Robust (S : Finset ℝ²) (T A : Finset Line) (v : Line → ℝ) (y : Line → ℝ²)
    (m g H R : ℕ) (D : Tests (Fin r)) (l : Line) : Prop :=
  ∃ V ⊆ A, 2*g ≤ V.card ∧ (∀ j ∈ V, Earlier T v y m (2*g) l j) ∧
    ∃ B ⊆ S, B.card ≤ 13*m ∧ supports S B (insert l V) ∧
      ∀ Y ⊆ B, g ≤ H*Y.card → B ⊆ run D R Y

lemma below (at' : A₀ ⊆ T) (u : Piece (sample P c) (inZone P c A₀) m (ratio C) B U)
    (vs : V ⊆ U) : supports S B V := by
  intro j a
  have b := u.all _ (vs a)
  exact ⟨b.1,fun _ e o => b.2 _ (Window.in_sample P c at' (u.sub (vs a)) e o) o⟩

lemma Robust.mono (hr : Robust S T A₀ v y m g H R D l) (a : A₀ ⊆ V₀) :
    Robust S T V₀ v y m g H R D l := by
  obtain ⟨V,vs,e⟩ := hr
  exact ⟨V,vs.trans a,e⟩

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.tail
#print axioms OrchardRoots.Broad.below
