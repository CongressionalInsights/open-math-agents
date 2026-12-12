import PatchScale

/-!
# Many local partners with all sixteen true joins nearby
-/

namespace OrchardRoots.Flow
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

lemma partners_mono (S : Finset ℝ²) (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²)
    (d : ℕ) (l : Line) (ut : U ⊆ T) (b : D ≤ H) :
    partners S U h v y d D l ⊆ partners S T h v y d H l := by
  intro k i
  obtain ⟨j,a⟩ := mem_filter.mp i
  obtain ⟨q,e⟩ := mem_filter.mp j
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨ut q,e⟩,?_⟩
  intro p ep w q eq c
  obtain ⟨ne,t,tie,dist⟩ := a p ep w q eq c
  exact ⟨ne,t,tie,dist.trans b⟩

theorem transverse_row (C : ℕ) (cp : 0 < C) :
    ∃ J H : ℕ, 0 < J ∧ 0 < H ∧
      ∀ {S : Finset ℝ²} {T : Finset Line} {d : ℕ}
        {v : Line → ℝ} {h : ℝ} {y : Line → ℝ²}, J ≤ d → H*d ≤ S.card →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h →
        (∀ l ∈ T, l ∈ four S) → Ordered S T h v → Marked S T y → S.card^2 ≤ C*T.card →
        ∃ l ∈ T, d^2 ≤ H*(partners S T h v y d (H*d) l).card := by
  obtain ⟨I,P,ip,pp,locate⟩ := patch_scale C cp
  let z := scaleCost (2*C)
  have zp : 0 < z := by unfold z scaleCost;positivity
  let R := P^2*z
  have rp : 0 < R := by unfold R;positivity
  obtain ⟨M,mp,w⟩ := patch_row R rp
  let L := z*M
  have lp : 0 < L := by unfold L;positivity
  let H := L + P*L + cellCost R
  have hp : 0 < H := by unfold H;omega
  refine ⟨I+M,H,by omega,hp,?_⟩
  intro S T d v h y md big cap u sub o mark dense
  have a : I ≤ L*d := le_trans (by omega : I ≤ d) (Nat.le_mul_of_pos_left _ lp)
  have b : L*d ≤ S.card := (Nat.mul_le_mul_right _ (show L ≤ H by unfold H;omega)).trans big
  obtain ⟨B,U,X,ut,g,hi,lo⟩ := locate a b cap u sub o mark dense
  have sb := g.four (fun _ e => sub _ (ut e))
  have ob := g.order (fun _ i => o _ (ut i))
  have mb := g.mark (fun _ i => mark _ (ut i))
  have ub : Good B h := u.mono (coe_subset.mpr (image_mono chart g.sub))
  have cb : NonCollinearFor 5 (B : Set ℝ²) := cap.subset (coe_subset.mpr g.sub)
  have bd : M*d ≤ B.card := by
    have k := expanded (lo.trans (Nat.mul_le_mul_left _ (physical sb)))
    apply Nat.le_of_mul_le_mul_left _ zp
    rw [←mul_assoc]
    exact k
  have den : B.card^2 ≤ R*U.card := by
    have small : (L*d)^2 ≤ z*U.card := lo
    calc
      _ ≤ (P*(L*d))^2 := Nat.pow_le_pow_left hi 2
      _ = P^2*(L*d)^2 := mul_pow P (L*d) 2
      _ ≤ P^2*(z*U.card) := Nat.mul_le_mul_left (P^2) small
      _ = _ := (mul_assoc (P^2) z U.card).symm
  obtain ⟨l,i,r⟩ := w (by omega : M ≤ d) bd g cb ub sb ob mb den
  have bh : B.card ≤ H*d := hi.trans (by
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (show P*L ≤ H by unfold H;omega))
  exact ⟨l,ut i,r.trans (Nat.mul_le_mul (show cellCost R ≤ H by unfold H;omega)
    (card_le_card (partners_mono S h v y d l ut bh)))⟩

theorem transverse_rows (C : ℕ) (cp : 0 < C) :
    ∃ J H : ℕ, 0 < J ∧ 0 < H ∧
      ∀ {S : Finset ℝ²} {T : Finset Line} {d : ℕ}
        {v : Line → ℝ} {h : ℝ} {y : Line → ℝ²}, J ≤ d → H*d ≤ S.card →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h →
        (∀ l ∈ T, l ∈ four S) → Ordered S T h v → Marked S T y →
        C*(T.filter fun l => H*(partners S T h v y d (H*d) l).card < d^2).card < S.card^2 := by
  obtain ⟨J,H,jp,hp,w⟩ := transverse_row C cp
  refine ⟨J,H,jp,hp,?_⟩
  intro S T d v h y md big cap u sub o mark
  let U := T.filter fun l => H*(partners S T h v y d (H*d) l).card < d^2
  have ut : U ⊆ T := filter_subset ..
  by_contra! e
  have ou : Ordered S U h v := fun _ i => o _ (ut i)
  have mu : Marked S U y := fun _ i => mark _ (ut i)
  obtain ⟨l,i,r⟩ := w md big cap u (fun _ j => sub _ (ut j)) ou mu e
  exact (mem_filter.mp i).2.not_ge (r.trans (Nat.mul_le_mul_left _
    (card_le_card (partners_mono S h v y d l ut le_rfl))))

end
end OrchardRoots.Flow

#print axioms OrchardRoots.Flow.partners_mono
#print axioms OrchardRoots.Flow.transverse_row
#print axioms OrchardRoots.Flow.transverse_rows
