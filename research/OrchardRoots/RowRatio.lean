import FactorPattern
import Margin
import Prepared

/-!
# A ratio that is constant along a row of aligned joins
-/

namespace OrchardRoots.Motion
open Finset MvPolynomial
open scoped Classical
noncomputable section
variable {ι I : Type} {x z u v : ι → P} {y : P} {s : ι → ℝ}

lemma room_of_cap [Fintype ι] {A : Finset P} {k : ℕ} (cap : Capped A k)
    (m : k+3 ≤ Fintype.card ι) (hk : 0 < k) (inj : Function.Injective x)
    (mem : ∀ i, x i ∈ A) : Room x := by
  constructor
  · obtain ⟨i,j,a,b,_,_,_,_,ij,ia,ib,ja,jb,ab⟩ := three_lt_card_iff.mp
      (show 3 < (univ : Finset ι).card by rw [card_univ];omega)
    exact ⟨i,j,a,b,ij,ia,ib,ja,jb,ab⟩
  intro i j ij
  exact off_three cap m inj mem (inj.ne ij)

structure Active (x z u v : ι → P) (y : P) (s : ι → ℝ) : Prop where
  cell : Cell x z y s
  first : admissible x z u
  second : admissible x z v

lemma Active.eqn (a : Active x z u v y s) (i j h : ι) :
    s j * value (quad x u v i j) y * value (sec x i h) y =
      s h * value (quad x u v i h) y * value (sec x i j) y := by
  simp only [sec,quad_eval,edge_value]
  exact proportional a.cell.on a.first a.second i j h

lemma Active.val_flip {i j : ι} (e : value (quad x u v i j) y ≠ 0) :
    value (quad x u v j i) y ≠ 0 := by
  rw [quad_flip _ _ _ i j]
  unfold value at *
  rwa [map_neg,neg_ne_zero]

lemma Active.incident (a : Active x z u v y s) {i j : ι}
    (n : value (quad x u v i j) y ≠ 0) {h : ι} (ih : i ≠ h) :
    value (quad x u v i h) y ≠ 0 := by
  intro e
  have r := a.eqn i j h
  rw [e,mul_zero,zero_mul,sec,edge_value] at r
  exact mul_ne_zero (mul_ne_zero (a.cell.nz j) n) (a.cell.sep i h ih) r

lemma Active.spread (a : Active x z u v y s) {i j : ι}
    (n : value (quad x u v i j) y ≠ 0) (k h : ι) (e : k ≠ h) :
    value (quad x u v k h) y ≠ 0 := by
  by_cases b : i = k
  · subst k
    exact a.incident n e
  exact a.incident (Active.val_flip (a.incident n b)) e

lemma Active.swap (a : Active x z u v y s) (i j k h : ι) :
    value (box x u v i j k h) y = value (box x u v i h k j) y := by
  have f := congrArg₂ (· * ·) (a.eqn i j h) (a.eqn k h j)
  apply mul_left_cancel₀ (mul_ne_zero (a.cell.nz j) (a.cell.nz h))
  unfold box
  unfold value at *
  simp only [map_mul]
  linear_combination f

lemma Active.compare (a : Active x z u v y s) {i j h : ι} {t : ℝ}
    (ij : i ≠ j) (e : quad x u v i j * sec x i h = C t * (quad x u v i h * sec x i j))
    (nz : value (quad x u v i h) y ≠ 0) :
    s h = t * s j := by
  have d : value (sec x i j) y ≠ 0 := by rw [sec,edge_value]; exact a.cell.sep i j ij
  apply mul_right_cancel₀ (mul_ne_zero nz d)
  have r := a.eqn i j h
  have g := congrArg (eval (atPt y)) e
  simp only [map_mul,eval_C] at g
  unfold value at *
  linear_combination s j * g - r

lemma box_degree (x u v : ι → P) (i j k h : ι) :
    (box x u v i j k h).totalDegree ≤ 6 := by
  have d (r s : ι) : (sec x r s).totalDegree ≤ 1 := aff_deg ..
  have q := (totalDegree_mul ..).trans
    (Nat.add_le_add (quad_degree x u v i j) (quad_degree x u v k h))
  have t := (totalDegree_mul ..).trans (Nat.add_le_add q (d i h))
  exact (totalDegree_mul ..).trans (Nat.add_le_add t (d k j))

/-- Six is enough because the two sides of every swap have degree at most six. -/
def determines (T : Finset I) (p : I → P) :=
  ∀ F : Curve, F.totalDegree ≤ 6 → (∀ a ∈ T, value F (p a) = 0) → F = 0

def rowResult (T : Finset I) (p : I → P) (w : I → ι → ℝ) :=
  ∃ h j : ι, h ≠ j ∧ ∃ t : ℝ, t ≠ 0 ∧ ∃ Q : Curve, Q ≠ 0 ∧ Q.totalDegree ≤ 2 ∧
    ∀ a ∈ T, value Q (p a) ≠ 0 → w a h = t * w a j

lemma along_row {T : Finset I} {p : I → P} {Z : I → ι → P} {w : I → ι → ℝ}
    (ne : T.Nonempty) (room : Room x) (det : determines T p)
    (act : ∀ a ∈ T, Active x (Z a) u v (p a) (w a)) (i j k : ι)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (du : u i = (1,0)) (dv : v i = (0,1)) :
    rowResult T p w := by
  obtain ⟨a,ha⟩ := ne
  have ac := act a ha
  obtain ⟨l,nq⟩ : ∃ l, quad x u v i l ≠ 0 := by
    rcases nontrivial_quad ac.cell ac.first ac.second i j k ij ik jk du dv with h|h
    · exact ⟨j,h⟩
    exact ⟨k,h⟩
  have qd := quad_degree x u v i l
  have some_pivot : ∃ b ∈ T, value (quad x u v i l) (p b) ≠ 0 := by
    by_contra! h
    exact nq (det _ (by omega) h)
  obtain ⟨b,hb,gb⟩ := some_pivot
  have pat : Pattern x u v := by
    refine ⟨ac.cell.distinct,?_,?_⟩
    · intro j h e he
      have nz := (act b hb).spread gb j h e
      rw [he] at nz
      exact nz (by simp [value])
    intro r s t d
    apply sub_eq_zero.mp
    apply det
    · exact (totalDegree_sub ..).trans (max_le (box_degree ..) (box_degree ..))
    intro c hc
    have h := (act c hc).swap r s t d
    unfold value at h ⊢
    rw [map_sub,sub_eq_zero]
    exact h
  obtain ⟨r,s,h,rs,rh,sh,t,nt,e⟩ := pat.constant_ratio room
  refine ⟨h,s,sh.symm,t,nt,_,nq,qd,?_⟩
  intro c hc alive
  exact (act c hc).compare rs e ((act c hc).spread alive r h rh)

theorem row_theorem {T : Finset I} {p : I → P} {Z X : I → ι → P} {w : I → ι → ℝ}
    {J : Type} {anchors : J → ι → P}
    (ne : T.Nonempty) (room : Room x) (det : determines T p)
    (same : ∀ a ∈ T, X a = x)
    (pre : ∀ a ∈ T, prepared X Z anchors a)
    (cell : ∀ a ∈ T, Cell (X a) (Z a) (p a) (w a))
    (i j k : ι) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ok : ¬ stuck anchors i x) :
    rowResult T p w := by
  obtain ⟨a,ha⟩ := ne
  have adj : ∀ b, perspective x (anchors b) := by
    rw [← same a ha]
    exact (pre a ha).1
  have free (d : P) : ∃ u, u i = d ∧ ∀ b, admissible x (anchors b) u := by
    by_contra! bad
    exact ok ⟨adj, d, fun u hu g => by obtain ⟨b,hb⟩ := bad u hu; exact hb (g b)⟩
  obtain ⟨u,du,hu⟩ := free (1,0)
  obtain ⟨v,dv,hv⟩ := free (0,1)
  apply along_row (Z := Z) ⟨a,ha⟩ room det _ i j k ij ik jk du dv
  intro b hb
  rw [← same b hb]
  exact ⟨cell b hb,(pre b hb).2 _ (by rw [same b hb]; exact hu),
    (pre b hb).2 _ (by rw [same b hb]; exact hv)⟩

end
end OrchardRoots.Motion

#print axioms OrchardRoots.Motion.row_theorem
