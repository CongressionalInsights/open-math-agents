import ZoneMenu

/-!
# Cost of explaining the outputs from small, pivot-independent pools
-/

namespace OrchardRoots.Zone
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

open History (position position_mono position_inj position_lt)
open Gap (menu step cost inputs Earlier)
open Wires
variable {d M i g f : ℕ} {F : Tests (Fin i)} {a p q : ℝ²} {ρ t t' : ℝ}
    {E : ℝ² → Finset ℝ²} {Y : Finset ℝ²}


def budget (E : ℝ² → Finset ℝ²) (S : Finset ℝ²) := ∑ q ∈ S, (E q).card

lemma sum_charge (D : Tests (Fin r)) (F : Tests (Fin i))
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (u : Good S h)
    (p : Trio S T y x z) (o : Ordered S T h v)
    (n : ρ ≠ 0) (a : A ⊆ T) (forward : Forward h ρ A x y)
    (mp : 0 < m) (dp : 0 < d) (sub : V ⊆ T)
    (light : ∀ l ∈ V, (allInputs S T h v m y l).card ≤ M)
    (e : ∀ q ∈ S, E q ⊆ S) :
    (V.filter (Resident D F T A v y x z m d E)).card ≤
      (budget E S + S.card)*factor D F M := by
  let Y := V.filter (Resident D F T A v y x z m d E)
  have maps : Set.MapsTo x ↑Y ↑S := fun l el => (p.first l (sub (mem_filter.mp el).1)).1
  have one (q) (eq : q ∈ S) : (Y.filter fun l => x l = q).card ≤
      ((E q).card+1)*factor D F M := by
    refine le_trans (card_le_card ?_) (one_charge D F cap u p o n a forward mp dp sub light (e q eq))
    intro l el
    obtain ⟨i,j⟩ := mem_filter.mp el
    obtain ⟨k,r⟩ := mem_filter.mp i
    exact mem_filter.mpr ⟨k,j,r⟩
  refine le_trans (card_eq_sum_card_fiberwise maps).le ((sum_le_sum one).trans ?_)
  rw [← sum_mul,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  exact le_rfl

def Outside (T A : Finset Line) (v : Line → ℝ) (y x : Line → ℝ²) (m d : ℕ)
    (E : ℝ² → Finset ℝ²) (l : Line) := inputs T A v y x m d l \ E (x l)

def Trapped (T A : Finset Line) (v : Line → ℝ) (y x : Line → ℝ²) (m d b g : ℕ)
    (E : ℝ² → Finset ℝ²) (l : Line) :=
  b*((Outside T A v y x m d E l).card+1) ≤ g

lemma trapped_resident (h : Gap.Direct D F T A v y x z m g b l)
    (t : Trapped T A v y x (m+g+g) (2*g) b g E l) :
    Resident D F T A v y x z (m+g+g) (2*g) E l := by
  refine menu_mono D F ?_ (h _ t)
  intro q eq
  obtain ⟨u,l⟩ := mem_sdiff.mp eq
  exact mem_inter.mpr ⟨u,Classical.byContradiction fun i => l (mem_sdiff.mpr ⟨u,i⟩)⟩

lemma small_pool {D' B : ℕ} (sz : C*D' ≤ S.card)
    (mass : C*D'*budget E S ≤ S.card^2) (cost : B ≤ (budget E S + S.card)*D') :
    C*B ≤ 2*S.card^2 := by
  calc
    _ ≤ C*((budget E S + S.card)*D') := Nat.mul_le_mul_left _ cost
    _ = C*D'*budget E S + C*D'*S.card := by ring
    _ ≤ S.card^2 + S.card*S.card := Nat.add_le_add mass (Nat.mul_le_mul_right _ sz)
    _ = _ := by ring

end
end OrchardRoots.Zone

#print axioms OrchardRoots.Zone.sum_charge
#print axioms OrchardRoots.Zone.trapped_resident
