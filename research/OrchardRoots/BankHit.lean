import FanInterior
import ZoneList

/-!
# A thick family in any given zone meets the list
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

open Zone (Good relative relative_value allInputs Prior budget Wires)
variable {d M : ℕ} {F : Tests (Fin r)} {a : ℝ²} {ρ s : ℝ} {E : ℝ² → Finset ℝ²}

open Grouping (Close nearby unique)
variable {j i₀ : Line} {f : ℕ}

open scoped symmDiff
variable {b e N₀ : ℕ} {I : ℝ² → Finset (Finset ℝ²)} {τ σ : ℝ}

open Band (above Near Fits)
variable {Q : Finset ℝ²} {𝓕 : Finset (Finset ℝ²)} {j₁ j₂ : Line}


lemma bank_hit {D : Tests (Fin (length (rounds (charge C) (4*charge C))))}
    (rule : Spans (charge C) (4*charge C) t D) (lib : Library Q h a d m 𝓕)
    (u : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (tr : Trio S T y x z) (o : Ordered S T h v)
    (near : Shallow S T h v a d) (sub : Q ⊆ S) (hit : ∀ j ∈ T, x j ∈ Q)
    (mp : 0 < m) (ma : m ≤ S.card) (md : m ≤ d) (tm : t ≤ m)
    (large : S.card*d < C*T.card) (lo : 8*(charge C)^2 ≤ m) :
    ∃ l ∈ T, l ∈ bank D (rounds (charge C) (4*charge C)) 𝓕 := by
  obtain ⟨A,as',V,vt,short,sup,B,U,w⟩ := short_piece u cap tr o near mp ma md large
  obtain ⟨W,wu,big,sz,same,h⟩ := rich_fiber tr vt sup w lo
  have wv := wu.trans w.sub
  have wt := wv.trans vt
  obtain ⟨l,el,k,ek,X,inc,n,both⟩ := inside_fiber tr o wt same big
  obtain ⟨P,ep,Y,ey,d⟩ := short_cover lib u sub tr o wt near
    (fun j i l e => short j (wv i) l (wv e)) (fun j e => hit j (wt e)) same el ek both
  have xb := inc.trans (image_subset_iff.mpr h)
  obtain ⟨Z,ez,c⟩ : ∃ Z ∈ 𝓕, B.card ≤ 4*charge C*(Z ∩ B).card := by
    rcases half_inside xb d big n sz with b|b
    · exact ⟨P,ep,b⟩
    exact ⟨Y,ey,b⟩
  have all := rule w (cap.subset as') tm _ inter_subset_right c
  have m := all.trans (run_mono _ _ (show Z ∩ B ⊆ Z from inter_subset_left))
  have erl := wt el
  have xp := tr.first l erl
  have yp := tr.pivot l erl
  have yl := (w.all l (wu el)).2 _ ((sup _ (wv el)).2 _ yp.1 yp.2) yp.2
  exact ⟨l,erl,mem_biUnion.mpr ⟨Z,ez,mem_image.mpr ⟨(x l,y l),
    mem_product.mpr ⟨m (h l el),m yl⟩,line_through (tr.sub l erl) xp.2 yp.2 (tr.xy l erl)⟩⟩⟩

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.bank_hit
