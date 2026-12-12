import PatternDensity

/-!
# One bounded-degree curve cannot meet a positive density of the original four-point lines at sample points
-/

namespace OrchardRoots.OneCurve
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Ordered Trio Marked)
open Cuts (level cuts cutsAt Expansion)

variable {S : Finset ℝ²} {T A : Finset Line} {h : ℝ}
  {x y z : Line → ℝ²} {v : Line → ℝ} {l j : Line} {p q : ℝ²}
  {m a d J H K r : ℕ} {g : ℝ → ℕ}

variable {F : Form}

/-- The curve need only capture one named mark per line. -/
theorem single_role (K d : ℕ) (kp : 0 < K) :
    ∃ N : ℕ, ∀ {S : Finset ℝ²} {T : Finset Line} {x y z : Line → ℝ²} {F : Form},
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → Trio S T y x z →
      F ≠ 0 → F.totalDegree ≤ d → (∀ l ∈ T, onCurve F (x l)) → K*T.card < S.card^2 := by
  obtain ⟨J,a,r,jp,_,e⟩ := Cuts.many_cuts (K*3^(d+1)) (depth d) (by positivity)
  refine ⟨max (2*J) (a*(2*J+1)^r),?_⟩
  intro S T x y z F large cap t nz lo onF
  obtain ⟨h,inj⟩ := shear (S.image chart)
  obtain ⟨v,o⟩ := History.any_shear t.sub inj
  have valid : Set.InjOn (key h) (↑S) := fun _ ep _ eq u =>
    chart.injective (inj (mem_image_of_mem _ ep) (mem_image_of_mem _ eq) u)
  obtain ⟨A,sub,mass,fixed⟩ := choose_pattern T x F h d
  have order : Ordered S A h v := fun _ el => o _ (sub el)
  have small := pattern_small e jp cap (restrict_trio t sub) order valid nz lo
    (fun _ el => onF _ (sub el)) fixed large
  rw [mul_assoc] at small
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ mass) small

def touched (S : Finset ℝ²) (F : Form) (l : Line) :=
  ∃ q ∈ S, q ∈ l ∧ onCurve F q

lemma give_marks (sub : ∀ l ∈ T, l ∈ four S) (hits : ∀ l ∈ T, touched S F l) :
    ∃ y x z, Trio S T y x z ∧ ∀ l ∈ T, onCurve F (x l) := by
  have choose (l) (el : l ∈ T) :
      ∃ y x z : ℝ², (y ∈ S ∧ y ∈ l) ∧ (x ∈ S ∧ x ∈ l) ∧ (z ∈ S ∧ z ∈ l) ∧
        x ≠ y ∧ z ≠ y ∧ x ≠ z ∧ onCurve F x := by
    obtain ⟨x,es,ex,root⟩ := hits l el
    let B := S.filter fun q => q ∈ l
    have bx : x ∈ B := mem_filter.mpr ⟨es,ex⟩
    have size : 1 < (B.erase x).card := by
      rw [card_erase_of_mem bx,show B.card = 4 from four_points (sub _ el)]
      decide
    obtain ⟨y,ey,z,ez,ne⟩ := one_lt_card.mp size
    obtain ⟨yx,by'⟩ := mem_erase.mp ey
    obtain ⟨zx,bz⟩ := mem_erase.mp ez
    exact ⟨y,x,z,mem_filter.mp by',⟨es,ex⟩,mem_filter.mp bz,yx.symm,ne.symm,zx.symm,root⟩
  choose! y x z q a b s t u v using choose
  exact ⟨y,x,z,⟨sub,q,a,b,s,t,u⟩,v⟩

/-- Arbitrary original subfamilies, all nonzero polynomials up to the stated
degree, and no second mark or orientation assumption. -/
theorem few_touched (K d : ℕ) (kp : 0 < K) :
    ∃ N : ℕ, ∀ {S : Finset ℝ²} {T : Finset Line} {F : Form}, N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) → (∀ l ∈ T, l ∈ four S) →
      F ≠ 0 → F.totalDegree ≤ d → (∀ l ∈ T, touched S F l) → K*T.card < S.card^2 := by
  obtain ⟨N,one⟩ := single_role K d kp
  refine ⟨N,?_⟩
  intro S T F large cap sub nz low hits
  obtain ⟨_,_,_,t,z⟩ := give_marks sub hits
  exact one large cap t nz low z

end
end OrchardRoots.OneCurve

#print axioms OrchardRoots.OneCurve.single_role
#print axioms OrchardRoots.OneCurve.few_touched
