import PackCost
import LinearEscape

/-!
# Forcing dense groups with legal links at a common pivot
-/

namespace OrchardRoots.Grouping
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
open Zone (Good Escape width budget Outside Trapped)
open Gap (index)
variable {d M i g f : ℕ} {F : Tests (Fin i)} {a p q : ℝ²} {ρ t t' : ℝ}
    {E : ℝ² → Finset ℝ²} {Y : Finset ℝ²}

variable {j t₀ n H : ℕ} {N : Finset Line}


def Link (x : Line → ℝ²) (E : ℝ² → Finset ℝ²) (p q : Line) :=
  x q ∉ E (x p)

def supply (T A : Finset Line) (v : Line → ℝ) (y x : Line → ℝ²)
    (E : ℝ² → Finset ℝ²) (m g : ℕ) (l : Line) :=
  A.filter fun k => Earlier T v y m (2*g) l k ∧ Link x E l k

def Batch (T : Finset Line) (v : Line → ℝ) (y x : Line → ℝ²)
    (E : ℝ² → Finset ℝ²) (j m : ℕ) :=
  Cluster y (index T v y) (Link x E) j m

lemma unique (u : Trio S T y x z) (o : Ordered S T h v) (a : A ⊆ T) :
    Unique A y (index T v y) := by
  intro p hp q hq eq e
  unfold Gap.index at e
  rw [eq] at e
  exact position_inj o u.sub (u.pivot _ (a hq)).1 (a hp)
    (eq ▸ (u.pivot _ (a hp)).2) (a hq) (u.pivot _ (a hq)).2 e

lemma good_feed (B : Finset Line) (d : j ≤ g) :
    Feeds y (index T v y) (Link x E) j m (supply T A v y x E m g) B := by
  intro p _ q hg
  obtain ⟨_,⟨a,b,c⟩,l⟩ := mem_filter.mp hg
  exact ⟨a,by omega,c,l⟩

lemma supply_size (lo : b ≤ g) (e : ¬Trapped T A v y x m (2*g) b g E l) :
    g ≤ 2*b*(supply T A v y x E m g l).card := by
  let F := Outside T A v y x m (2*g) E l
  have sub : F ⊆ (supply T A v y x E m g l).image x := by
    intro q eq
    obtain ⟨i,w⟩ := mem_sdiff.mp eq
    obtain ⟨k,p,rfl⟩ := mem_image.mp i
    obtain ⟨a,r⟩ := mem_filter.mp p
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨a,r,w⟩,rfl⟩
  have sz : g < b*(F.card+1) := lt_of_not_ge e
  have yp : 1 ≤ F.card := by
    by_contra! r
    rw [show F.card = 0 by omega] at sz
    simp only [zero_add,mul_one] at sz
    omega
  have bound := (card_le_card sub).trans card_image_le
  have v := Nat.mul_le_mul_left b (show F.card+1 ≤ 2*(supply T A v y x E m g l).card by omega)
  exact ((sz.trans_le v).le.trans_eq (by ring))

theorem batch_step (p : Trio S T y x z) (o : Ordered S T h v)
    (a : A ⊆ T) (mass : S.card^2 ≤ C*A.card)
    (jp : 0 < j) (n : j ≤ g) (lo : b ≤ g)
    (loss : 2*C*(A.filter (Trapped T A v y x (width f g) (2*g) b g E)).card < S.card^2) :
    ∃ W ⊆ A, S.card^2 ≤ tax (2*C) (f+2) (2*b) * W.card ∧
      ∀ d ≤ width f g, ∀ U ⊆ W, U.Nonempty → Batch T v y x E j d U →
        ∃ l ∈ A, l ∉ U ∧ Batch T v y x E j (width f g) (insert l U) := by
  let P := Trapped T A v y x (width f g) (2*g) b g E
  let N := A.filter fun l => ¬ P l
  have m : S.card^2 ≤ 2*C*N.card := by
    have g := congrArg (C*·) (show (A.filter P).card + N.card = A.card from
      card_filter_add_card_filter_not P)
    rw [mul_add] at g
    rw [mul_assoc] at loss ⊢
    change 2*(C*(A.filter P).card) < S.card^2 at loss
    omega
  have big (l) (e : l ∈ N) := supply_size lo (mem_filter.mp e).2
  have gp := jp.trans_le n
  exact packed (unique p o a) (show N ⊆ A from filter_subset ..)
    (show 0 < width f g by unfold width;omega) gp
    (show width f g = (f+2)*g by unfold width;ring)
    (good_feed N n) big (fun _ _ => filter_subset ..) m jp

end
end OrchardRoots.Grouping

#print axioms OrchardRoots.Grouping.unique
#print axioms OrchardRoots.Grouping.supply_size
#print axioms OrchardRoots.Grouping.batch_step
