import ZoneSize
import AllWindows

/-!
# The signs changed between two positions at one pivot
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


def along (h : ℝ) (a p : ℝ²) (s : ℝ) :=
  Belt.spot s ((relative h 1 a).value p s)

def seen (h : ℝ) (A : Finset ℝ²) (p : ℝ²) (s : ℝ) :=
  A.filter fun q => val h s (chart p) < val h s (chart q)

lemma along_paint (h : ℝ) (a : ℝ²) (A : Finset ℝ²) (p : ℝ²) (s : ℝ) :
    Belt.paint (relative h 1 a) A (along h a p s) = seen h A p s := by
  ext q
  simp only [along,Belt.spot_paint,Belt.region,seen,mem_filter,relative_value,
    one_mul,sub_lt_sub_iff_right]

lemma at_anchor (tr : Trio S T y x z) (o : Ordered S T h v)
    (el : l ∈ T) (ea : a ∈ S) (al : a ∈ l) (A : Finset ℝ²) :
    (relative h 1 a).act A (v l) = seen h A (y l) (v l) := by
  ext q
  simp only [Wires.act,mem_filter,seen,relative_value,one_mul,sub_pos,
    o _ el _ (tr.pivot _ el).1 (tr.pivot _ el).2 _ ea al]

lemma strict_cross (u : Good S h) (ep : p ∈ S) (eq : q ∈ S) (ne : q ≠ p)
    (touch : val h s (chart p) = val h s (chart q))
    (lo : τ < s) (hi : s < σ) (a : q ∈ A) :
    q ∈ seen h A p τ ∆ seen h A p σ := by
  have d : coord h (chart p) ≠ coord h (chart q) := fun e => ne (u.injective ep eq e).symm
  simp only [mem_symmDiff,seen,mem_filter,a,true_and,not_lt]
  unfold Sweep.val at touch ⊢
  rcases lt_or_gt_of_ne d with t|t
  · right
    have z := sub_pos.mpr t
    constructor
    · nlinarith only [touch,mul_pos (sub_pos.mpr hi) z]
    nlinarith only [touch,mul_pos (sub_pos.mpr lo) z]
  left
  have z := sub_pos.mpr t
  constructor
  · nlinarith only [touch,mul_pos (sub_pos.mpr lo) z]
  nlinarith only [touch,mul_pos (sub_pos.mpr hi) z]

lemma crosses_by (l : τ ≤ σ) (lo : val h τ (chart q) ≤ val h τ (chart p))
    (hi : val h σ (chart p) < val h σ (chart q)) :
    ∃ s, τ ≤ s ∧ s < σ ∧ val h s (chart p) = val h s (chart q) := by
  let J := relative h 1 p
  have a : J.value q τ ≤ J.value p τ := by
    simpa only [J,relative_value,one_mul,sub_le_sub_iff_right] using lo
  have b : J.value p σ < J.value q σ := by
    simpa only [J,relative_value,one_mul,sub_lt_sub_iff_right] using hi
  obtain ⟨s,i,j,e⟩ := Zone.transition a b l
  simp only [J,relative_value,one_mul,sub_left_inj] at e
  exact ⟨_,i,j,e⟩

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.along_paint
#print axioms OrchardRoots.Broad.at_anchor
#print axioms OrchardRoots.Broad.strict_cross
#print axioms OrchardRoots.Broad.crosses_by
