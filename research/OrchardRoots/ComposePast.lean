import MixedUniform

/-!
# Replacing earlier last marks by first marks without entering the gap
-/

namespace OrchardRoots.Gap
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Partition Trio Marked Key zone past)

variable {S B W : Finset ℝ²} {T U V A : Finset Line} {C m R K : ℕ}
  {x y z : Line → ℝ²} {v : Line → ℝ} {h : ℝ} {l k : Line}

open Recover (Works length)
open Freeze (From contains degree touches)
open Shift (Tests)
open History (Ordered)
variable {r s b : ℕ} {D : Tests (Fin r)}

open Window (Listed Uniform Reads Rectangle near rate)
open History (position position_mono position_inj position_lt)
variable {g d i f : ℕ} {F : Tests (Fin i)} {H Y Z : Finset ℝ²} {q : ℝ²}

variable {P : Partition S T v m y}
open Window (single_class class_near)

lemma shift {j : Line} (u : k = l ∨ k ∈ near T v g y l)
    (e : Earlier T v y m (4*g) k j) :
    Earlier T v y (m+g) (3*g) l j := by
  rcases u with rfl|n
  · exact e.weaken (by omega) (by omega)
  exact (e.after_near n (by omega)).weaken le_rfl (by omega)

lemma expand {j : Line} (e : Earlier T v y (m+g) (3*g) l j)
    (read : Reads T A v y x z D g b j) (w : b*(W.card+1) ≤ g) :
    z j ∈ step D (inputs T A v y x (m+g+g) (2*g) l \ W) := by
  apply mem_step.mpr
  refine Or.inr ((read W w).mono ?_)
  apply sdiff_subset_sdiff _ Subset.rfl
  apply image_mono
  intro i ei
  obtain ⟨a,n⟩ := mem_inter.mp ei
  exact mem_filter.mpr ⟨a,(e.before_near n (by omega)).weaken le_rfl (by omega)⟩

lemma compose (bp : 0 < b) (va : V ⊆ A)
    (one : ∀ j ∈ V, Reads T A v y x z D g b j)
    (u : k = l ∨ k ∈ near T v g y l)
    (inf : inferred F T V v y x z m g k q)
    (w : b*(W.card+1) ≤ g) :
    q ∈ step F (step D (inputs T A v y x (m+g+g) (2*g) l \ W)) := by
  have size : W.card ≤ g :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ bp).trans w)
  refine step_mono F ?_ (inf W size)
  intro p ep
  obtain ⟨c,r⟩ := mem_sdiff.mp ep
  rcases mem_union.mp c with q|q
  · obtain ⟨j,e,rfl⟩ := mem_image.mp q
    obtain ⟨ej,hj⟩ := mem_filter.mp e
    exact keep D _ (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨va ej,
      (shift u hj).weaken (by omega) (by omega)⟩),r⟩)
  obtain ⟨j,e,rfl⟩ := mem_image.mp q
  obtain ⟨ej,hj⟩ := mem_filter.mp e
  exact expand (shift u hj) (one _ ej) w

def Direct (D : Tests (Fin r)) (F : Tests (Fin i)) (T A : Finset Line) (v : Line → ℝ)
    (y x z : Line → ℝ²) (m g b : ℕ) (l : Line) :=
  ∀ W : Finset ℝ², b*(W.card+1) ≤ g →
    z l ∈ menu D F (inputs T A v y x (m+g+g) (2*g) l \ W)

lemma direct_z (bp : 0 < b) (va : V ⊆ A)
    (one : ∀ j ∈ V, Reads T A v y x z D g b j)
    (u : inferred F T V v y x z m g l (z l)) :
    Direct D F T A v y x z m g b l := by
  intro W w
  exact keep D _ (compose bp va one (Or.inl rfl) u w)

lemma direct_x (bp : 0 < b) (va : V ⊆ A)
    (one : ∀ j ∈ V, Reads T A v y x z D g b j)
    (us : ∀ j ∈ U, inferred F T V v y x z m g j (x j))
    (e : Reads T U v y x z D g b l) :
    Direct D F T A v y x z m g b l := by
  intro W w
  apply mem_step.mpr
  refine Or.inr ((e W w).mono ?_)
  intro q eq
  obtain ⟨j,ej,rfl⟩ := mem_image.mp (mem_sdiff.mp eq).1
  obtain ⟨s,n⟩ := mem_inter.mp ej
  exact compose bp va one (Or.inr n) (us _ s) w

end
end OrchardRoots.Gap

#print axioms OrchardRoots.Gap.compose
#print axioms OrchardRoots.Gap.direct_x
#print axioms OrchardRoots.Gap.direct_z
