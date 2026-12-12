import RootedPatch

/-!
# Keeping many well separated partners at almost every center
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

def Group (S : Finset ℝ²) (T : Finset Line) (h : ℝ) (v : Line → ℝ)
    (y : Line → ℝ²) (d r H R : ℕ) (l : Line) :=
  ∃ B ⊆ S, d ≤ B.card ∧ B.card ≤ H*d ∧
    ∃ (U : Finset Line) (W : Finset ℝ²) (V : Finset Line),
      Piece B U B.card R W V ∧
        ∃ G ⊆ partners S T h v y d (H*d) l, d^2 ≤ 2*H*G.card ∧
          supports S W (insert l G) ∧ ∀ k ∈ G, Spread S h v y l k r

lemma Rooted.make (u : Good S h) (o : Ordered S T h v) (mark : Marked S T y)
    (sub : ∀ l ∈ T, l ∈ four S) (root : Rooted S T h v y d H R l)
    (a : l ∉ losses T (alerts S T h v y d r) (2*H) d) : Group S T h v y d r H R l := by
  obtain ⟨B,s,b,c,U,Y,V,p,sup,i,vt,sz⟩ := root
  let G := partners S V h v y d (H*d) l
  let Z := T.filter fun k => (l,k) ∈ alerts S T h v y d r
  have lower : 2*H*Z.card < d^2 := lt_of_not_ge fun h => a (mem_filter.mpr ⟨vt i,h⟩)
  have small : G.card ≤ (G \ Z).card + Z.card := by
    have e : G ⊆ (G \ Z) ∪ Z := by
      intro k hk
      by_cases q : k ∈ Z
      · exact mem_union_right _ q
      exact mem_union_left _ (mem_sdiff.mpr ⟨hk,q⟩)
    exact (card_le_card e).trans (card_union_le ..)
  have mass : d^2 ≤ 2*H*(G \ Z).card := by
    have e := Nat.mul_le_mul_left (2*H) small
    rw [mul_add,mul_assoc 2 H G.card] at e
    change d^2 ≤ H*G.card at sz
    omega
  have inc : G ⊆ V := fun _ j => (mem_filter.mp (mem_filter.mp j).1).1
  refine ⟨B,s,b,c,U,Y,V,p,G \ Z,sdiff_subset.trans (Flow.partners_mono S h v y d l vt le_rfl),
    mass,?_,?_⟩
  · intro k j
    rcases mem_insert.mp j with rfl|w
    · exact sup _ i
    exact sup _ (inc (mem_sdiff.mp w).1)
  intro k j
  obtain ⟨z,n⟩ := mem_sdiff.mp j
  obtain ⟨m,t⟩ := mem_filter.mp z
  have near : (l,k) ∈ neighbors S T h v y d := mem_filter.mpr
    ⟨mem_product.mpr ⟨vt i,vt (inc z)⟩,(mem_filter.mp m).2⟩
  exact spread u o mark sub near (fun p e pl q g qk => (t p e pl q g qk).1)
    (fun b => n (mem_filter.mpr ⟨vt (inc z),b⟩))

lemma root_mono (ut : U ⊆ T) (e : Rooted S U h v y d H R l) :
    Rooted S T h v y d H R l := by
  obtain ⟨B,s,b,c,A,W,V,p,sup,i,vt,sz⟩ := e
  exact ⟨B,s,b,c,A,W,V,p,sup,i,vt.trans ut,sz⟩

theorem many_separated (C : ℕ) (cp : 0 < C) :
    ∃ J H R : ℕ, 0 < J ∧ 0 < H ∧ 0 < R ∧
      ∀ {S : Finset ℝ²} {T : Finset Line} {r d : ℕ}
        {v : Line → ℝ} {h : ℝ} {y : Line → ℝ²}, J ≤ d → H*d ≤ S.card →
        0 < r → factor (2*C) (2*H)*r ≤ d →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h →
        (∀ l ∈ T, l ∈ four S) → Ordered S T h v → Marked S T y →
        C*(T.filter fun l => ¬ Group S T h v y d r H R l).card < S.card^2 := by
  obtain ⟨J,H,R,jp,hp,rp,k⟩ := find_root (2*C) (by positivity)
  refine ⟨J,H,R,jp,hp,rp,?_⟩
  intro S T r d v h y jd big pos ds cap u sub o mark
  let G := T.filter fun l => ¬Rooted S T h v y d H R l
  let F := losses T (alerts S T h v y d r) (2*H) d
  have bound : 2*C*G.card < S.card^2 := by
    by_contra! e
    have gt : G ⊆ T := filter_subset ..
    have og : Ordered S G h v := fun l i => o _ (gt i)
    have mg : Marked S G y := fun l i => mark _ (gt i)
    obtain ⟨l,i,b⟩ := k jd big cap u (fun _ z => sub _ (gt z)) og mg e
    exact (mem_filter.mp i).2 (root_mono gt b)
  have small : 2*C*F.card ≤ S.card^2 := few_losses u cap o mark sub
    (by positivity) (by positivity) pos ds
  have inc : (T.filter fun l => ¬ Group S T h v y d r H R l) ⊆ G ∪ F := by
    intro l i
    obtain ⟨t,g⟩ := mem_filter.mp i
    by_cases a : l ∈ F
    · exact mem_union_right _ a
    exact mem_union_left _ (mem_filter.mpr ⟨t,fun e => g (Rooted.make u o mark sub e a)⟩)
  refine (Nat.mul_le_mul_left C ((card_le_card inc).trans (card_union_le ..))).trans_lt ?_
  rw [mul_add]
  rw [mul_assoc] at bound small
  omega

end
end OrchardRoots.Spacing

#print axioms OrchardRoots.Spacing.Rooted.make
#print axioms OrchardRoots.Spacing.many_separated
