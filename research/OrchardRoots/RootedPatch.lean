import ClashingRows

/-!
# Keeping the center and the partners in a single recoverable set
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
variable {a₀ : Ray} {O Z : Finset Ray} {N : ℕ}
variable {D b I : ℕ}
variable {p' q' a' b' : ℝ²} {σ τ ι : ℝ} {r t₀ : ℕ}
  {e e' : ℝ² × ℝ²} {I₀ : Finset (ℝ² × ℝ²)}
open Zone (relative_value)

open OrchardRoots.Flow (neighbors view partners sight code Mix pool)

open OrchardRoots.Flow (Patch scaleCost cellCost)
open Broad (Piece Spans rounds run)
open Track (supports)
open Shift (Tests)
open Recover (length)
variable {W₀ : Finset ℝ²} {U₀ : Finset Line}

/-- The point set and the line witnesses do not depend on the subsequently
specified fraction of inputs to be used for algebraic recovery. -/
def Rooted (S : Finset ℝ²) (T : Finset Line) (h : ℝ) (v : Line → ℝ)
    (y : Line → ℝ²) (d H R : ℕ) (l : Line) :=
  ∃ B ⊆ S, d ≤ B.card ∧ B.card ≤ H*d ∧
    ∃ (U : Finset Line) (W : Finset ℝ²) (V : Finset Line),
      Piece B U B.card R W V ∧ supports S W V ∧ l ∈ V ∧ V ⊆ T ∧
      d^2 ≤ H*(partners S V h v y d (H*d) l).card

lemma within (g : Patch S B T X h v y) (ut : U ⊆ T) :
    Patch S B U X h v y :=
  ⟨g.sub,fun l i => g.fixed l (ut i),fun l i => g.keep l (ut i)⟩

lemma bring_back (g : Patch S B U X h v y) (p : Piece B U B.card R W₀ V) :
    supports S W₀ V := by
  intro l i
  exact ⟨(p.all l i).1,fun a e w => (p.all l i).2 a (g.keep l (p.sub i) a e w) w⟩

lemma piece_size (p : Piece B U B.card R W₀ V) :
    B.card^2 ≤ R^2*V.card := by
  have b : B.card*W₀.card ≤ R*V.card :=
    (Nat.le_add_right ..).trans p.mass
  calc
    _ = B.card*B.card := sq _
    _ ≤ B.card*(R*W₀.card) := Nat.mul_le_mul_left _ p.large
    _ = R*(B.card*W₀.card) := by ring
    _ ≤ R*(R*V.card) := Nat.mul_le_mul_left _ b
    _ = _ := by ring

theorem find_root (C : ℕ) (cp : 0 < C) :
    ∃ J H R : ℕ, 0 < J ∧ 0 < H ∧ 0 < R ∧
      ∀ {S : Finset ℝ²} {T : Finset Line} {d : ℕ}
        {v : Line → ℝ} {h : ℝ} {y : Line → ℝ²}, J ≤ d → H*d ≤ S.card →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h →
        (∀ l ∈ T, l ∈ four S) → Ordered S T h v → Marked S T y → S.card^2 ≤ C*T.card →
        ∃ l ∈ T, Rooted S T h v y d H R l := by
  obtain ⟨I,P,ip,pp,locate⟩ := Flow.patch_scale C cp
  let z := scaleCost (2*C)
  have zp : 0 < z := by unfold z Flow.scaleCost;positivity
  let R := 2*(P^2*z)
  have rp : 0 < R := by unfold R;positivity
  obtain ⟨M,mp,w⟩ := Flow.patch_row (R^2) (by positivity)
  let L := z*M
  have lp : 0 < L := by unfold L;positivity
  let H := L + P*L + cellCost (R^2)
  have hp : 0 < H := by unfold H;omega
  refine ⟨I+M,H,R,by omega,hp,rp,?_⟩
  intro S T d v h y md big cap u sub o mark dense
  have a : I ≤ L*d := le_trans (by omega : I ≤ d) (Nat.le_mul_of_pos_left _ lp)
  have b : L*d ≤ S.card := (Nat.mul_le_mul_right _ (show L ≤ H by unfold H;omega)).trans big
  obtain ⟨B,U,X,ut,g,hi,lo⟩ := locate a b cap u sub o mark dense
  have sb := g.four (fun _ e => sub _ (ut e))
  have ub : Good B h := u.mono (coe_subset.mpr (image_mono chart g.sub))
  have cb : NonCollinearFor 5 (B : Set ℝ²) := cap.subset (coe_subset.mpr g.sub)
  have bd : M*d ≤ B.card := by
    have k := Flow.expanded (lo.trans (Nat.mul_le_mul_left _ (Flow.physical sb)))
    apply Nat.le_of_mul_le_mul_left _ zp
    rw [←mul_assoc]
    exact k
  have db := (Nat.le_mul_of_pos_left d mp).trans bd
  have mass : Broad.bill B.card B ≤ R*U.card := by
    have small : (L*d)^2 ≤ z*U.card := lo
    have sz : B.card^2 ≤ P^2*z*U.card := calc
      _ ≤ (P*(L*d))^2 := Nat.pow_le_pow_left hi 2
      _ = P^2*(L*d)^2 := mul_pow P (L*d) 2
      _ ≤ P^2*(z*U.card) := Nat.mul_le_mul_left (P^2) small
      _ = _ := (mul_assoc (P^2) z U.card).symm
    change B.card*B.card + B.card^2 ≤ 2*(P^2*z)*U.card
    rw [←sq, mul_assoc 2,two_mul]
    exact Nat.add_le_add sz sz
  obtain ⟨W,V,p⟩ := Broad.select_piece sb (card_pos.mp (by omega)) mass
  have g' := within g p.sub
  have vt := p.sub.trans ut
  have ob := g'.order (fun _ i => o _ (vt i))
  have mb := g'.mark (fun _ i => mark _ (vt i))
  obtain ⟨l,i,r⟩ := w (by omega : M ≤ d) bd g' cb ub (fun _ i => sb _ (p.sub i)) ob mb (piece_size p)
  have bh : B.card ≤ H*d := hi.trans (by
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (show P*L ≤ H by unfold H;omega))
  refine ⟨l,vt i,B,g.sub,db,bh,U,W,V,p,bring_back g p,i,vt,?_⟩
  exact r.trans (Nat.mul_le_mul (show cellCost (R^2) ≤ H by unfold H;omega)
    (card_le_card (Flow.partners_mono S h v y d l Subset.rfl bh)))

end
end OrchardRoots.Spacing

#print axioms OrchardRoots.Spacing.bring_back
#print axioms OrchardRoots.Spacing.piece_size
#print axioms OrchardRoots.Spacing.find_root
