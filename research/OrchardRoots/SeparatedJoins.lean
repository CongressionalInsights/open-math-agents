import JoinPressure

/-!
# Separating all eighteen lines spanned by eight selected marks
-/

namespace OrchardRoots.Spacing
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
variable {D b I : ℕ}
variable {p' q' a' b' : ℝ²} {σ τ ι : ℝ} {r t₀ : ℕ}
  {e e' : ℝ² × ℝ²} {I₀ : Finset (ℝ² × ℝ²)}
open Zone (relative_value)

open OrchardRoots.Flow (neighbors view partners sight code Mix pool)


def Distinct (S : Finset ℝ²) (l k : Line) :=
  ∀ p ∈ S, p ∈ l → ∀ q ∈ S, q ∈ k → p ≠ q

def Spread (S : Finset ℝ²) (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²)
    (l k : Line) (r : ℕ) :=
  r < Belt.dist (code S h v y l) (code S h v y k) ∧
    ∀ p ∈ S, p ∈ l → ∀ q ∈ S, q ∈ k →
      r < Belt.dist (code S h v y l) (join S h p q) ∧
      r < Belt.dist (code S h v y k) (join S h p q) ∧
      ∀ p' ∈ S, p' ∈ l → ∀ q' ∈ S, q' ∈ k → (p,q) ≠ (p',q') →
        r < Belt.dist (join S h p q) (join S h p' q')

lemma flip (near : (l,k) ∈ neighbors S T h v y d) :
    (k,l) ∈ neighbors S T h v y d := by
  obtain ⟨g,b⟩ := mem_filter.mp near
  exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp g).symm,(Belt.flip ..).le.trans b⟩

theorem spread (u : Good S h) (o : Ordered S T h v) (mark : Marked S T y)
    (sub : ∀ l ∈ T, l ∈ four S) (near : (l,k) ∈ neighbors S T h v y d)
    (ne : Distinct S l k) (a : (l,k) ∉ alerts S T h v y d r) : Spread S h v y l k r := by
  have left (p) (e : p ∈ S) (i : p ∈ l) : k ∉ umbrella S h p r :=
    fun b => a (mem_union_right _ (mem_union_left _ (counted near e i b)))
  have right (q) (e : q ∈ S) (i : q ∈ k) : l ∉ umbrella S h q r :=
    fun b => a (mem_union_right _ (mem_union_right _
      (mem_image.mpr ⟨(k,l),counted (flip near) e i b,rfl⟩)))
  obtain ⟨hl,hk⟩ := mem_product.mp (mem_filter.mp near).1
  constructor
  · exact lt_of_not_ge fun d => right _ (mark _ hk).1 (mark _ hk).2
      (appears u o mark sub hl (t := v k) d)
  intro p ep pl q eq qk
  have n := ne p ep pl q eq qk
  refine ⟨?_,?_,?_⟩
  · apply lt_of_not_ge
    intro d
    rw [reverse u ep eq n] at d
    exact right q eq qk (appears u o mark sub hl (t := time h q p) d)
  · exact lt_of_not_ge fun d => left p ep pl (appears u o mark sub hk (t := time h p q) d)
  intro p' ep' pl' q' eq' qk' diff
  have n' := ne p' ep' pl' q' eq' qk'
  apply lt_of_not_ge
  intro d
  by_cases g : p = p'
  · subst p'
    exact left _ ep pl (repeated (sub _ hk) eq qk eq' qk'
      (fun h => diff (Prod.ext rfl h)) n' d)
  by_cases c : q = q'
  · subst q'
    rw [reverse u ep eq n,reverse u ep' eq n'] at d
    exact right _ eq qk (repeated (sub _ hl) ep pl ep' pl' g n'.symm d)
  exact a (mem_union_left _ (opposite (sub _ hl) (sub _ hk) ep pl eq qk ep' pl' eq' qk'
    n n' g c d))

end
end OrchardRoots.Spacing

#print axioms OrchardRoots.Spacing.spread
