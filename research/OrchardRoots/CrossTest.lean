import LocalPencil

/-!
# Taking short sections across a moving pencil
-/

namespace OrchardRoots.Glass
open Finset
open scoped Classical
noncomputable section

open Zone (Wires)
open Belt (dist triangle)
open scoped symmDiff
variable {α : Type} {f : Wires α} {S A B X Y W : Finset α} {s t u : ℝ} {d m R : ℕ}
open scoped EuclideanGeometry
open Belt (paint region spot)
variable {b c v r w z : ℝ} {p q : α} {a₀ b₀ : ℝ²}

def test (f : Wires α) (u b : ℝ) : Wires α where
  offset := fun p => f.value p u
  speed := fun p => b * f.speed p - 1

lemma test_code (f : Wires α) (S : Finset α) (u b w : ℝ) :
    (test f u b).act S w = region f S (u+b*w) w := by
  ext q
  simp only [Zone.Wires.act,region,mem_filter]
  refine and_congr_right fun _ => ?_
  simp only [Zone.Wires.value,test]
  constructor <;> intro k <;> linarith

lemma test_point (l : a₀ 0 ≤ u + b*a₀ 1) (r : u + b*b₀ 1 ≤ b₀ 0) :
    ∃ z ∈ segment ℝ a₀ b₀, z 0 = u + b*z 1 := by
  rcases l.eq_or_lt with e|e
  · exact ⟨a₀,left_mem_segment ℝ ..,e⟩
  let L := u + b*a₀ 1 - a₀ 0
  let R := b₀ 0 - (u + b*b₀ 1)
  have lp : 0 < L := sub_pos.mpr e
  have rp : 0 ≤ R := sub_nonneg.mpr r
  have tot : 0 < L+R := add_pos_of_pos_of_nonneg lp rp
  let x := R / (L+R)
  let y := L / (L+R)
  have h : x+y = 1 := by
    unfold x y
    rw [←add_div,add_comm R,div_self tot.ne']
  have k : x*L = y*R := by unfold x y;ring
  refine ⟨_,⟨x,y,div_nonneg rp tot.le,div_nonneg lp.le tot.le,h,rfl⟩,?_⟩
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  unfold L R at k
  linear_combination -k + u*h

lemma test_touch (f : Wires α) (S : Finset α)
    (l : s ≤ u+b*v) (r : u+b*w ≤ t) :
    ∃ z, dist ((test f u b).act S z) (region f S s v) ≤
      dist (region f S s v) (region f S t w) := by
  obtain ⟨p,a,e⟩ := test_point (a₀ := spot s v) (b₀ := spot t w) l r
  refine ⟨p 1,?_⟩
  rw [test_code,←e]
  have k : dist (paint f S p) (paint f S (spot s v)) ≤
      dist (paint f S (spot s v)) (paint f S (spot t w)) :=
    card_le_card (Belt.between a)
  rw [Belt.spot_paint,Belt.spot_paint] at k
  exact k

lemma test_near (f : Wires α) (x : dist X (region f S s v) ≤ d)
    (y : dist X (region f S t w) ≤ d)
    (e : (s ≤ u+b*v ∧ u+b*w ≤ t) ∨ (t ≤ u+b*w ∧ u+b*v ≤ s)) :
    ∃ z, dist X ((test f u b).act S z) ≤ 3*d := by
  have go {s t v w : ℝ} (x : dist X (region f S s v) ≤ d)
      (y : dist X (region f S t w) ≤ d) (l : s ≤ u+b*v) (r : u+b*w ≤ t) :
      ∃ z, dist X ((test f u b).act S z) ≤ 3*d := by
    obtain ⟨z,h⟩ := test_touch f S l r
    have k := h.trans ((triangle _ X _).trans (Nat.add_le_add ((Belt.flip ..).le.trans x) y))
    refine ⟨z,(triangle _ _ _).trans ((Nat.add_le_add x ((Belt.flip ..).le.trans k)).trans ?_)⟩
    omega
  exact e.elim (fun i => go x y i.1 i.2) (fun i => go y x i.1 i.2)

end
end OrchardRoots.Glass

#print axioms OrchardRoots.Glass.test_code
#print axioms OrchardRoots.Glass.test_point
#print axioms OrchardRoots.Glass.test_touch
#print axioms OrchardRoots.Glass.test_near
