import OneSideEscape

/-!
# Many earlier marks outside any pool of small total size across all pivots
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


lemma Trapped.shrink (t : Trapped T A v y x m d b g E l) (ba : U ⊆ A) :
    Trapped T U v y x m d b g E l := by
  have j : Outside T U v y x m d E l ⊆ Outside T A v y x m d E l :=
    sdiff_subset_sdiff (Gap.inputs_mono ba) Subset.rfl
  exact (Nat.mul_le_mul_left b (Nat.add_le_add (card_le_card j) le_rfl)).trans t

lemma both_sides (reg : Gap.Valid D F (8*C) b s f)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (u : Good S h)
    (p : Trio S T y x z) (o : Ordered S T h v) (lo : s ≤ g) (gp : 0 < g)
    (hi : f*g ≤ S.card) (a : A ⊆ T)
    (e : ∀ q ∈ S, E q ⊆ S)
    (sz : 8*C*factor D F (8*C*width f g) ≤ S.card)
    (mass : 8*C*factor D F (8*C*width f g)*budget E S ≤ S.card^2) :
    C*(A.filter (Trapped T A v y x (width f g) (2*g) b g E)).card < S.card^2 := by
  let hit := fun ρ : ℝ => A.filter fun j =>
    0 < ρ * (coord h (chart (x j)) - coord h (chart (y j)))
  let trapped := fun (Y : Finset Line) => Y.filter (Trapped T Y v y x (width f g) (2*g) b g E)
  have sub (ρ) : hit ρ ⊆ A := filter_subset ..
  have loss (ρ : ℝ) (r : ρ ≠ 0) : 8*C*(trapped (hit ρ)).card < 4*S.card^2 :=
    one_side reg cap u p o lo gp hi r ((sub ρ).trans a)
      (fun _ j => (mem_filter.mp j).2) e sz mass
  have cover : trapped A ⊆ trapped (hit 1) ∪ trapped (hit (-1)) := by
    intro j z
    obtain ⟨el,t⟩ := mem_filter.mp z
    have d : coord h (chart (x j)) ≠ coord h (chart (y j)) := fun b =>
      p.xy _ (a el) (u.injective (p.first _ (a el)).1 (p.pivot _ (a el)).1 b)
    apply mem_union.mpr
    rcases lt_or_gt_of_ne d with b|b
    · exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨el,by linarith⟩,t.shrink (sub _)⟩)
    exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨el,by linarith⟩,t.shrink (sub _)⟩)
  have d := Nat.mul_le_mul_left C ((card_le_card cover).trans (card_union_le ..))
  rw [mul_add] at d
  have j := loss _ one_ne_zero
  have l := loss _ (neg_ne_zero.mpr one_ne_zero)
  rw [mul_assoc] at j l
  change C*(trapped A).card < _
  omega

def Escape (C b s f : ℕ) : Prop :=
  ∀ g ≥ s, ∃ J : ℕ, 0 < J ∧
    ∀ {S : Finset ℝ²} {T : Finset Line} {x y z : Line → ℝ²} {h : ℝ}
      {v : Line → ℝ} {E : ℝ² → Finset ℝ²}, J ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) → Good S h → Trio S T y x z → Ordered S T h v →
      (∀ q ∈ S, E q ⊆ S) → J*budget E S ≤ S.card^2 →
      ∀ A ⊆ T, C*(A.filter (Trapped T A v y x (width f g) (2*g) b g E)).card < S.card^2

/-- Pools of allowed source marks vary arbitrarily with the target's first mark,
but are shared across its different pivots. With small enough total pool size,
almost every target sees many distinct marks outside its pool in a fixed
earlier interval. The interval and the required number grow at the same rate. -/
theorem escape (C : ℕ) (cp : 0 < C) :
    ∃ b s f, 0 < b ∧ b ≤ s ∧ 0 < f ∧ Escape C b s f := by
  obtain ⟨b,s,f,bp,bs,fp,r,i,D,F,reg⟩ := Gap.valid (8*C) (by positivity)
  refine ⟨b,s,f,bp,bs,fp,fun g lo => ?_⟩
  have gp := bp.trans_le (bs.trans lo)
  let B := 8*C*factor D F (8*C*width f g)
  refine ⟨max (f*g) B,lt_of_lt_of_le (Nat.mul_pos fp gp) (le_max_left ..),?_⟩
  intro S T x y z h v E large cap u p o e mass A a
  exact both_sides reg cap u p o lo gp ((le_max_left ..).trans large) a e
    ((le_max_right ..).trans large)
    ((Nat.mul_le_mul_right _ (le_max_right ..)).trans mass)

end
end OrchardRoots.Zone

#print axioms OrchardRoots.Zone.both_sides
#print axioms OrchardRoots.Zone.escape
