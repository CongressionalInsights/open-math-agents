import BeltCatalog
import PencilInterval

/-!
# Two small sets cover every forbidden crossing of a short angular group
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


def Light (S : Finset ℝ²) (T : Finset Line) (h : ℝ) (v : Line → ℝ)
    (y : Line → ℝ²) (C m : ℕ) (k : Line) :=
  (allInputs S T h v m y k).card ≤ C*m

theorem group_catalog (cap : NonCollinearFor 5 (S : Set ℝ²))
    (u : Good S h) (tr : Trio S T y x z) (o : Ordered S T h v)
    (at' : Atlas S h E (C*m+4) (C*(m+g)+4) I) (vt : V ⊆ T)
    (el : l ∈ T) (ea : a ∈ ally S y l) (es : E a ⊆ S)
    (en : Encloses T V v y m k τ) (ej : j ∈ V)
    (near : Earlier T v y g 1 l j)
    (kl : Light S T h v y C m k) (ll : Light S T h v y C (m+g) l) :
    ∃ P ∈ I a, ∃ Q ∈ I a, ∀ i ∈ V,
      ∀ q ∈ E a, q ∈ i → q ≠ y l → q ∈ P ∪ Q := by
  obtain ⟨same,time,width⟩ := en.extended tr vt ej near
  obtain ⟨aa,al⟩ := mem_filter.mp (mem_erase.mp ea).2
  have d := moved_bound cap time.le width es ll
  rw [←at_anchor tr o el aa al,same] at d
  obtain ⟨P,ep,Q,eq,w⟩ := (at' a aa).2.2 (y k) τ (v k) (v l)
    (moved_bound cap en.1.le en.2.1 es kl) d
  refine ⟨P,ep,Q,eq,?_⟩
  intro i ei q eq qi ne
  obtain ⟨s,t,yik,_⟩ := en.2.2 i ei
  have pv := tr.pivot _ (vt ei)
  have touch := o _ (vt ei) _ pv.1 pv.2 _ (es eq) qi
  rw [same] at ne
  rw [yik] at touch pv
  exact w (strict_cross u pv.1 (es eq) ne touch s t eq)

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.group_catalog
