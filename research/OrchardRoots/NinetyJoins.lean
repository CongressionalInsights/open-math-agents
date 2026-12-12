import AllSpanned

/-!
# A complete quadrangle with exactly ninety different joins on the marked set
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
open OrchardRoots.Flow (pool scaleCost)
variable {Y : Ban} {B₀ U₀ : Finset Line} {c₀ : Line} {x : Quad}
open Menelaus (badPairs)
variable {Λ : ℝ² → ℝ² → ℝ² → Finset ℝ²} {α₀ β₀ γ₀ : ℝ²}
variable {i' j' k' j₁ i₁ k₁ i₂ j₂ : Fin 4} {p' q' z : ℝ²} {β : ℕ}

lemma Exact.two (a : Exact S G f u) (i : l ∈ spanLines (marks S G f u) \ edges G f u) :
    (hitsOf (marks S G f u) l).card = 2 := by
  obtain ⟨e,n⟩ := mem_sdiff.mp i
  obtain ⟨p,ep,q,eq,ne,rfl⟩ := span_pair e
  have h : hitsOf (marks S G f u) line[ℝ,p,q] = {p,q} := by
    ext z
    simp only [hitsOf,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨ez,zl⟩
      by_contra! g
      exact n (a p ep q eq z ez ne g.2.symm g.1 zl)
    rintro (rfl|rfl)
    · exact ⟨ep,left_mem_affineSpan_pair ..⟩
    exact ⟨eq,right_mem_affineSpan_pair ..⟩
  rw [h,card_pair ne]

lemma Selected.ordinary (a : Selected S G f h v y d r w R P (extend3 S) u) (g : Roles S G f) :
    (spanLines (marks S G f u) \ edges G f u).card = 84 := by
  have x := span_total (marks S G f u)
  have sub := edges_span (u := u) g
  rw [←sum_sdiff sub,a.1.1.sixteen g] at x
  have cost (l) (e : l ∈ edges G f u) : (hitsOf (marks S G f u) l).offDiag.card = 12 := by
    rw [offDiag_card,four_on g e]
  have rest (l) (e : l ∈ spanLines (marks S G f u) \ edges G f u) :
      (hitsOf (marks S G f u) l).offDiag.card = 2 := by
    rw [offDiag_card,(a.exact g).two e]
  rw [sum_congr rfl rest,sum_congr rfl cost,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    a.1.1.six g] at x
  omega

theorem Selected.ninety (a : Selected S G f h v y d r w R P (extend3 S) u) (g : Roles S G f) :
    (spanLines (marks S G f u)).card = 90 := by
  have e := a.ordinary g
  rw [card_sdiff_of_subset (edges_span g),a.1.1.six g] at e
  omega

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.Exact.two
#print axioms OrchardRoots.Frame.Selected.ordinary
#print axioms OrchardRoots.Frame.Selected.ninety
