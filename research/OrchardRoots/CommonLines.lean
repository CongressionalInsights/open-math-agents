import HalfWindow
import OneSideEscape

/-!
# All short-window predictions attached to any one of four points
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


def price (F : Tests (Fin r)) (R M : ℕ) :=
  Zone.rate (M+4) * (cost F)^[R] (2*(M+4))

theorem one_list (F : Tests (Fin r)) (R M : ℕ)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (u : Good S h)
    (tr : Trio S T y x z) (o : Ordered S T h v) (mp : 0 < m)
    (n : ρ ≠ 0) (aa : a ∈ S) (e : Y ⊆ S) :
    ∃ Z : Finset ℝ², Z.card ≤ (Y.card+1)*price F R M ∧
      ∀ l ∈ T, a ∈ l → (allInputs S T h v m y l).card ≤ M →
      run F R (half S Y T h ρ v m y l) ⊆ Z := by
  obtain ⟨U,sz,size,c⟩ := Zone.shallow_windows
    ((Zone.relative_inj u n a).mono (coe_subset.mpr e))
    ((Zone.relative_cap cap n a h).subset e) M
  let b := (cost F)^[R] (2*(M+4))
  refine ⟨U.biUnion (run F R),?_,?_⟩
  · have g : (U.biUnion (run F R)).card ≤ U.card*b :=
      card_biUnion_le_card_mul _ _ _ fun B a => run_cost F R (size B a)
    exact (g.trans (Nat.mul_le_mul_right b sz)).trans_eq (mul_assoc ..)
  intro l el al low
  obtain ⟨t,le,ge⟩ := half_window tr o el e n aa al mp
  obtain ⟨H,j,q⟩ := c _ _ _ ((card_le_card ge).trans low)
  exact fun _ h => mem_biUnion.mpr ⟨H,j,run_mono F R (le.trans q) h⟩

def Visible (S : Finset ℝ²) (E : ℝ² → Finset ℝ²) (T : Finset Line) (h ρ : ℝ)
    (v : Line → ℝ) (m : ℕ) (y : Line → ℝ²) (F : Tests (Fin r)) (R : ℕ) (l : Line) :=
  ∃ a ∈ S, a ∈ l ∧ a ≠ y l ∧ y l ∈ run F R (half S (E a) T h ρ v m y l)

theorem visible_count (F : Tests (Fin r)) (R : ℕ)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (u : Good S h)
    (tr : Trio S T y x z) (o : Ordered S T h v) (mp : 0 < m)
    (n : ρ ≠ 0) (sub : V ⊆ T) (e : ∀ a ∈ S, E a ⊆ S)
    (light : ∀ l ∈ V, (allInputs S T h v m y l).card ≤ M) :
    (V.filter (Visible S E T h ρ v m y F R)).card ≤ (budget E S + S.card)*price F R M := by
  have choose_list (a) (ea : a ∈ S) := one_list F R M cap u tr o mp n ea (e a ea)
  choose! Z sz incl using choose_list
  let D := fun a : ℝ² => (Z a).image fun q => line[ℝ,a,q]
  have c : V.filter (Visible S E T h ρ v m y F R) ⊆ S.biUnion D := by
    intro l el
    obtain ⟨i,a,ea,al,ne,w⟩ := mem_filter.mp el
    have f := tr.sub l (sub i)
    have m := incl a ea l (sub i) al (light l i) w
    exact mem_biUnion.mpr ⟨a,ea,mem_image.mpr ⟨y l,m,line_through f al
      (tr.pivot _ (sub i)).2 ne⟩⟩
  refine (card_le_card c).trans (card_biUnion_le.trans ?_)
  have d (a) (ea : a ∈ S) : (D a).card ≤ ((E a).card+1)*price F R M :=
    card_image_le.trans (sz a ea)
  refine (sum_le_sum d).trans_eq ?_
  rw [← sum_mul,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  rfl

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.one_list
#print axioms OrchardRoots.Broad.visible_count
