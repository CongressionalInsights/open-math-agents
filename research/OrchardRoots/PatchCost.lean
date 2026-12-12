import PatchStrip

/-!
# Removing the separator neighborhoods and retaining a dense patch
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

lemma dense_row (F : Line → Finset Line) (pos : 0 < n)
    (sz : T.card ≤ n^2) (t : T.Nonempty)
    (b : n^2*d^2 ≤ K*G.card)
    (ok : ∀ l k : Line, (l,k) ∈ G → l ∈ T ∧ k ∈ F l) :
    ∃ l ∈ T, d^2 ≤ K*(F l).card := by
  obtain ⟨l,e,m⟩ := exists_max_image T (fun w => (F w).card) t
  let L := fun i => (F i).image fun j => (i,j)
  have sub : G ⊆ T.biUnion L := by
    rintro ⟨i,j⟩ a
    obtain ⟨q,u⟩ := ok i j a
    exact mem_biUnion.mpr ⟨i,q,mem_image.mpr ⟨j,u,rfl⟩⟩
  have high : G.card ≤ n^2*(F l).card :=
    (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ (F l).card
      (fun k i => card_image_le.trans (m k i))).trans (Nat.mul_le_mul_right _ sz))
  refine ⟨l,e,Nat.le_of_mul_le_mul_left ?_ (show 0 < n^2 by positivity)⟩
  exact b.trans ((Nat.mul_le_mul_left _ high).trans_eq (by ring))

lemma away_dense (dense : B.card^2 ≤ C*T.card) (cap : Z.card ≤ guardSize J)
    (each : ∀ a, (sight B T h v y a d).card ≤ L*B.card*d)
    (small : 2*C*guardSize J*L*d ≤ B.card) :
    B.card^2 ≤ 2*C*(away B T h v y d Z).card := by
  let F := fun a => sight B T h v y (anchor h a) d
  have w : (Z.biUnion F).card ≤ guardSize J*(L*B.card*d) :=
    (card_biUnion_le_card_mul Z F _ (fun a _ => each _)).trans (Nat.mul_le_mul_right _ cap)
  have upper : 2*C*(Z.biUnion F).card ≤ B.card^2 := by
    refine (Nat.mul_le_mul_left _ w).trans ?_
    calc
      _ = B.card*(2*C*guardSize J*L*d) := by ring
      _ ≤ B.card*B.card := Nat.mul_le_mul_left _ small
      _ = _ := by ring
  have sub : T ⊆ away B T h v y d Z ∪ Z.biUnion F := by
    intro l e
    by_cases q : l ∈ Z.biUnion F
    · exact mem_union_right _ q
    exact mem_union_left _ (mem_sdiff.mpr ⟨e,q⟩)
  have b := Nat.mul_le_mul_left (2*C) ((card_le_card sub).trans (card_union_le ..))
  rw [mul_add,mul_assoc 2 C T.card] at b
  omega

def cellCost (C : ℕ) := 2*scaleCost (2*C)

theorem patch_row (C : ℕ) (cp : 0 < C) :
    ∃ M : ℕ, 0 < M ∧
      ∀ {S B : Finset ℝ²} {T : Finset Line} {d : ℕ} {X : Finset ℝ²}
        {v : Line → ℝ} {h : ℝ} {y : Line → ℝ²}, M ≤ d → M*d ≤ B.card →
        Patch S B T X h v y → NonCollinearFor 5 (B : Set ℝ²) → Good B h →
        (∀ l ∈ T, l ∈ four B) → Ordered B T h v → Marked B T y →
        B.card^2 ≤ C*T.card →
        ∃ l ∈ T, d^2 ≤ cellCost C*(partners S T h v y d B.card l).card := by
  obtain ⟨J,H,jp,_,find⟩ := frequent_pairs (2*C) (by positivity)
  obtain ⟨m,L,_,_,up⟩ := sight_size
  let M := 2*C*guardSize J*L + 32*J + m
  have mp : 0 < M := by unfold M;omega
  refine ⟨M,mp,?_⟩
  intro S B T d X v h y md big g cap u sub o mark dense
  have db : d ≤ B.card := (Nat.le_mul_of_pos_left d mp).trans big
  have nd := mp.trans_le md
  have nb := nd.trans_le db
  obtain ⟨Z,E,n,e,b,w⟩ := guards g cap u o mark jp (by unfold M at md;omega) d
  have bound : 2*C*guardSize J*L*d ≤ B.card :=
    (Nat.mul_le_mul_right _ (show 2*C*guardSize J*L ≤ M by unfold M;omega)).trans big
  have den := away_dense dense n (fun a => up (a := a)
    (by unfold M at md;omega : m ≤ B.card) (by unfold M at md;omega : m ≤ d) cap u sub o mark) bound
  let U := away B T h v y d Z
  have ut : U ⊆ T := sdiff_subset
  have sub' (l) (i : l ∈ U) := sub l (ut i)
  have ord : Ordered B U h v := fun l i => o _ (ut i)
  have mar : Marked B U y := fun l i => mark _ (ut i)
  obtain ⟨G,gs,low,clear⟩ := find (by unfold M at md;omega : J ≤ d) db cap u sub' ord mar den e b
  have t : T.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((show 0 < B.card^2 by positivity).trans_le dense))
  refine dense_row _ nb (physical sub) t low ?_
  intro l k i
  have ex := gs i
  refine ⟨ut (mem_product.mp (mem_filter.mp ex).1).1,w l k ex ?_⟩
  intro p ep a q eq c
  have z := clear _ i p ep a q eq c
  exact ⟨z.1,z.2.1⟩

end
end OrchardRoots.Flow

#print axioms OrchardRoots.Flow.dense_row
#print axioms OrchardRoots.Flow.away_dense
#print axioms OrchardRoots.Flow.patch_row
