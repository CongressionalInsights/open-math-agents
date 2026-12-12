import RichFrames

/-!
# Any two nearby lines sharing a mark are nearby in the full pencil there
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

def role (f : Line → Fin 4 → ℝ²) (i : Fin 4) := fun l => f l i

lemma Roles.marks (s : Roles S T f) (i : Fin 4) : Marked S T (role f i) :=
  fun _ e => s.mark _ e i

lemma Roles.three (s : Roles S T f) (i : Fin 4) :
    ∃ x z, Trio S T (role f i) x z := by
  have k : 1 < ((univ : Finset (Fin 4)).erase i).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    decide
  obtain ⟨j,a,b,c,n⟩ := one_lt_card.mp k
  exact ⟨role f j,role f b,s.physical,s.marks i,s.marks j,s.marks b,
    fun _ e => (s.different _ e).ne (mem_erase.mp a).1,
    fun _ e => (s.different _ e).ne (mem_erase.mp c).1,fun _ e => (s.different _ e).ne n⟩

lemma before (u : Good S h) (o : Ordered S T h v) (mark : Marked S T y)
    (sub : ∀ l ∈ T, l ∈ four S) (ea : a ∈ S) (el : l ∈ T) (al : a ∈ l)
    (ek : k ∈ T) (ak : a ∈ k)
    (near : dist (code S h v y l) (code S h v y k) ≤ 2*d)
    :
    position T v a (v l) < position T v a (v k) + (4*d+3) := by
  let U := (T.filter fun j => a ∈ j).filter fun j => v j < v l
  let V := (T.filter fun j => a ∈ j).filter fun j => v j < v k
  have b : U \ V ⊆ T := fun _ i => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp i).1).1).1
  have t : ∀ j ∈ U \ V, a ∈ j := fun _ i => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp i).1).1).2
  have e (j) (i : j ∈ U \ V) : dist (code S h v y j) (code S h v y l) ≤ 2*d := by
    obtain ⟨p,q⟩ := mem_sdiff.mp i
    obtain ⟨m,r⟩ := mem_filter.mp p
    have f : v k ≤ v j := le_of_not_gt fun n => q (mem_filter.mpr ⟨m,n⟩)
    rw [Belt.flip,Flow.change_mark o mark el ea al,Flow.change_mark o mark (b i) ea (t _ i)]
    rw [Flow.change_mark o mark el ea al,Flow.change_mark o mark ek ea ak] at near
    exact (Glass.sweep_dist S h a (.inr ⟨f,r.le⟩)).trans near
  have z := Flow.inner_marks u o mark sub b ea t e
  have w := card_le_card_sdiff_add_card (s := U) (t := V)
  change U.card < V.card + (4*d+3)
  omega

lemma close_rank (s : Roles S T f) (u : Good S h) (o : Ordered S T h v)
    (mark : Marked S T y) (el : l ∈ T) (ek : k ∈ T) (eq : f k i = f l i)
    (near : dist (code S h v y l) (code S h v y k) ≤ 2*d) (lt : v k < v l) :
    Earlier T v (role f i) (4*d+3) 1 l k := by
  have a := s.mark l el i
  have b := (s.mark k ek i).2
  rw [eq] at b
  refine ⟨eq,?_,?_⟩
  · unfold index role
    rw [eq]
    exact History.position_lt ek b lt
  unfold index role
  rw [eq]
  exact before u o mark s.physical a.1 el a.2 ek b near

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.Roles.three
#print axioms OrchardRoots.Frame.before
#print axioms OrchardRoots.Frame.close_rank
