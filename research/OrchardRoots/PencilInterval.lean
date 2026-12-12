import SignDistance

/-!
# A short angular interval that still works from a distant observer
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


def Encloses (T V : Finset Line) (v : Line → ℝ) (y : Line → ℝ²)
    (m : ℕ) (k : Line) (τ : ℝ) : Prop :=
  τ < v k ∧ index T v y k < position T v (y k) τ + m ∧
    ∀ j ∈ V, τ < v j ∧ v j < v k ∧ y j = y k ∧ index T v y j < index T v y k

lemma common_interval (tr : Trio S T y x z) (vt : V ⊆ T)
    (vp : V.Nonempty) (bp : 0 < b) (prev : ∀ j ∈ V, Earlier T v y m (2*b) k j) :
    ∃ τ, Encloses T V v y m k τ := by
  obtain ⟨i,ei,best⟩ := exists_min_image V v vp
  obtain ⟨τ,lt,w⟩ := retreat T v (y k) (v i)
  obtain ⟨_,_,before,high⟩ := mem_filter.mp ((prev i ei).past tr (vt ei) (by positivity))
  refine ⟨τ,lt.trans before,by rw [w];exact high,?_⟩
  intro j ej
  have p := prev j ej
  have b := p.2.1
  exact ⟨lt.trans_le (best j ej),(mem_filter.mp (p.past tr (vt ej) (by positivity))).2.2.1,
    p.1,by omega⟩

lemma Encloses.extended (tr : Trio S T y x z) (st : Encloses T V v y m k τ)
    (vt : V ⊆ T) (ej : j ∈ V) (c : Earlier T v y g 1 l j) :
    y l = y k ∧ τ < v l ∧ index T v y l < position T v (y l) τ + (m+g) := by
  obtain ⟨le,_,eq,w⟩ := st.2.2 _ ej
  have same := c.1.symm.trans eq
  refine ⟨same,le.trans (mem_filter.mp (c.past tr (vt ej) one_pos)).2.2.1,?_⟩
  rw [same]
  have z := c.2.2
  have i := st.2.1
  omega

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.common_interval
#print axioms OrchardRoots.Broad.Encloses.extended
